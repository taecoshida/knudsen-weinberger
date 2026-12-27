import KWComplete

/- Base -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


structure P (E : Type u) where
  val : Law E
  ok : finiteLaw val
instance : CoeFun (P E) (fun _ => (E → ℝ) → ℝ) := ⟨P.val⟩
def row {n} (r : Row E n) : P E := ⟨law r,n,r,rfl⟩
def S (μ : P E) := {x | 0 < atom μ.val x}
theorem fin (μ : P E) : (S μ).Finite := by
  obtain ⟨_,n,r,rfl⟩ := μ
  refine (Set.finite_range (pos r)).subset ?_
  intro x hx
  obtain ⟨i,hi,_⟩ := atom_index r hx
  exact ⟨i,hi⟩
theorem exp_sum (μ : P E) (f : E → ℝ) (s : Finset E) (hs : S μ ⊆ (s : Set E)) :
    μ f = ∑ x ∈ s, atom μ.val x * f x := by
  obtain ⟨_,n,r,rfl⟩ := μ
  change law r f = _
  rw [frozen_sum r f (s ∪ univ.image (pos r))
    (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))]
  symm
  apply sum_subset subset_union_left
  intro x _ hx
  have a : atom (law r) x ≤ 0 := le_of_not_gt (fun t => hx (hs t))
  rw [le_antisymm a (mass_nn r {x}),zero_mul]
theorem sumS (μ : P E) (f : E → ℝ) :
    μ f = ∑ x ∈ (fin μ).toFinset, atom μ.val x * f x :=
  exp_sum μ f _ (by simp)
theorem mono (μ : P E) {f g : E → ℝ} (h : ∀ x ∈ S μ, f x ≤ g x) : μ f ≤ μ g := by
  rw [sumS μ f,sumS μ g]
  exact sum_le_sum fun i hi =>
    have e : i ∈ S μ := (fin μ).mem_toFinset.mp hi
    mul_le_mul_of_nonneg_left (h i e) (le_of_lt e)
theorem cong (μ : P E) {f g : E → ℝ} (h : ∀ x ∈ S μ, f x = g x) : μ f = μ g :=
  le_antisymm (mono μ fun x a => (h x a).le) (mono μ fun x a => (h x a).ge)
@[simp] theorem cst (μ : P E) (c : ℝ) : μ (fun _ => c) = c := by
  obtain ⟨μ,n,r,rfl⟩ := μ
  change (∑ i, wt r i * c) = c
  rw [← sum_mul,norm,one_mul]
theorem add (μ : P E) (f g : E → ℝ) : μ (fun x => f x + g x) = μ f + μ g := by
  rw [sumS, sumS μ f,sumS μ g]
  simp only [mul_add,sum_add_distrib]
theorem sub (μ : P E) (f g : E → ℝ) : μ (fun x => f x - g x) = μ f - μ g := by
  rw [sumS, sumS μ f,sumS μ g]
  simp only [mul_sub,sum_sub_distrib]
theorem scale (μ : P E) (c : ℝ) (f : E → ℝ) : μ (fun x => c * f x) = c * μ f := by
  rw [sumS, sumS μ f,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem exch {ι : Type*} (μ : P E) (s : Finset ι) (f : ι → E → ℝ) :
    μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ (f i) := by
  simp only [sumS μ, mul_sum]
  rw [sum_comm]
theorem posE (μ : P E) {f : E → ℝ} (h : ∀ x ∈ S μ, 0 ≤ f x) : 0 ≤ μ f :=
  (cst μ 0).symm.le.trans (mono μ h)
theorem bound (μ : P E) {c : ℝ} {f : E → ℝ} (h : ∀ x ∈ S μ, f x ≤ c) : μ f ≤ c :=
  (mono μ h).trans (cst μ c).le
theorem nonempty (μ : P E) : (S μ).Nonempty := by
  obtain ⟨_,n,r,rfl⟩ := μ
  exact has_atom n _ ⟨r,rfl⟩
theorem ext {μ ν : P E} (h : ∀ g, μ g = ν g) : μ = ν := by
  cases μ; cases ν; congr; exact funext h

def send (f : E → X) (a : P E) : P X := ⟨fun g => a (g ∘ f),by
  obtain ⟨_,n,r,rfl⟩ := a
  exact ⟨n,⟨(f ∘ pos r,wt r),r.property⟩,rfl⟩⟩
theorem sendS (f : E → X) (a : P E) : S (send f a) ⊆ f '' S a := by
  intro x hx
  by_contra h
  have z : a (fun y => if f y ∈ ({x} : Set X) then (1:ℝ) else 0) = 0 :=
    (cong a (g:=fun _ => 0) (fun y hy => ite_eq_right (fun e => h ⟨y,hy,e⟩))).trans (cst a 0)
  exact (lt_irrefl 0) (lt_of_lt_of_eq hx z)

end KW.R
end

/- Metric -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
def L (a b : P E) := (metric E).lpDist a.val b.val
theorem Llt (a b : P E) (e : ℝ) :
    L a b < e ↔ ∃ t, 0 < t ∧ t < e ∧ (metric E).near a.val b.val t := by
  obtain ⟨_,_,r,rfl⟩ := a
  obtain ⟨_,_,s,rfl⟩ := b
  exact (metric E).lpDist_lt r s e
theorem Lnear {a b : P E} {e : ℝ} (h : L a b < e) : (metric E).near a.val b.val e := by
  obtain ⟨_,_,ht,h'⟩ := (Llt _ _ _).mp h
  exact h'.mono ht.le
theorem Lnn (a b : P E) : 0 ≤ L a b := by
  by_contra! h
  obtain ⟨t,ht,ht',_⟩ := (Llt _ _ _).mp h
  exact not_lt.mpr ht.le ht'
theorem Lsym (a b : P E) : L a b ≤ L b a := by
  apply le_of_forall_gt
  intro e he
  obtain ⟨t,ht,ht',h⟩ := (Llt _ _ _).mp he
  exact (Llt _ _ _).mpr ⟨t,ht,ht',h.flip⟩
theorem atomComp (a b : P E) (h : L a b = 0) (x : E) : atom a.val x ≤ atom b.val x := by
  let U := ((S b) \ {x})ᶜ
  have hx : U ∈ 𝓝 x := (show (S b \ {x}).Finite from (fin b).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp [U])
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp hx
  by_contra! ha
  let t := min d ((atom a.val x - atom b.val x)/2)
  have ht : L a b < t := h.trans_lt (lt_min hd (half_pos (sub_pos.mpr ha)))
  have z := (Lnear ht).1 {x} U (by
    intro y hy v hv
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact hu (Metric.mem_ball'.mpr (hv.trans_le (min_le_left _ _))))
  have eq : mass b.val U = atom b.val x := by
    apply cong
    intro y hy
    by_cases e : y = x
    · simp [U,e]
    simp [U,hy,e]
  rw [eq] at z
  change atom a.val x ≤ _ at z
  linarith [show t ≤ (atom a.val x - atom b.val x)/2 from min_le_right _ _]
instance : MetricSpace (P E) where
  dist := L
  dist_self := by
    rintro ⟨_,n,r,rfl⟩
    apply le_antisymm _ (Lnn _ _)
    apply le_of_forall_gt
    intro e he
    exact (Llt _ _ _).mpr ⟨e/2,half_pos he,half_lt_self he,(metric E).self_near r (half_pos he)⟩
  dist_comm := fun a b => le_antisymm (Lsym a b) (Lsym b a)
  dist_triangle := by
    intro a b c
    apply le_of_forall_gt
    intro e he
    let t := (e-(L a b+L b c))/3
    have ht : 0 < t := by unfold t;linarith
    exact (Llt _ _ _).mpr ⟨L a b+t+(L b c+t),
      by linarith [Lnn a b,Lnn b c],by unfold t;linarith,
      (Lnear (lt_add_of_pos_right (L a b) ht)).trans (Lnear (lt_add_of_pos_right (L b c) ht))⟩
  eq_of_dist_eq_zero := by
    intro a b h
    have k : L b a = 0 := le_antisymm ((Lsym _ _).trans h.le) (Lnn _ _)
    have e := fun x => le_antisymm (atomComp a b h x) (atomComp b a k x)
    obtain ⟨_,_,r,rfl⟩ := a
    obtain ⟨_,_,s,rfl⟩ := b
    exact ext (fun f => congrFun (ext_law r s e) f)
theorem close {a b : P E} {e : ℝ} (h : dist a b < e) :
    (metric E).near a.val b.val e := Lnear h
theorem reflSide {a b : P E} {e : ℝ} (h : (metric E).side a.val b.val e) :
    (metric E).side b.val a.val e := by
  have cm (p : P E) (A : Set E) : mass p.val Aᶜ = 1 - mass p.val A := by
    unfold mass
    rw [← cst p 1,← sub]
    apply cong
    intro x _
    by_cases hx : x ∈ A <;> simp [hx]
  intro A B hAB
  have z := h Bᶜ Aᶜ (fun x hx y hy t => hx (hAB y t x (by rw [(metric E).sym];exact hy)))
  rw [cm,cm] at z
  linarith
theorem close' {a b : P E} {e : ℝ} (he : 0 < e) (h : (metric E).side a.val b.val e) :
    dist a b ≤ e := le_of_forall_gt fun c hc =>
  (Llt a b c).mpr ⟨e,he,hc,h,reflSide h⟩

end KW.R
end

/- Weak -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
def win (μ : P E) (x : E) : Set E :=
  {y | ∀ z ∈ S μ, z ≠ x → dist y x < dist y z}
theorem win_nhds (μ : P E) (x : E) : win μ x ∈ 𝓝 x := by
  apply (eventually_all_finite (fin μ)).mpr
  intro z _; by_cases h : z = x
  · exact Eventually.of_forall fun _ g => (g h).elim
  have w : ∀ᶠ y in 𝓝 x, dist y x < dist y z :=
    (continuous_id.dist (continuous_const (y:=x))).continuousAt.eventually_lt
      (continuous_id.dist (continuous_const (y:=z))).continuousAt
        (by simpa using dist_pos.mpr (Ne.symm h))
  exact w.mono fun _ t _ => t

theorem lower {p : X → P E} {z : X} (hp : ContinuousAt p z)
    {g : X → E → ℝ} (hn : ∀ w y, 0 ≤ g w y)
    (hg : ∀ x ∈ S (p z), ContinuousAt (fun u : X × E => g u.1 u.2) (z,x))
    {a : ℝ} (ha : a < p z (g z)) : ∀ᶠ w in 𝓝 z, a < p w (g w) := by
  let μ := p z
  let s := (fin μ).toFinset
  let b (t : ℝ) (x : E) := max (g z x - t) 0
  let H (t : ℝ) := ∑ x ∈ s, b t x * (atom μ.val x - t)
  have ch : Continuous H := continuous_finsetSum s fun _ _ =>
    (((continuous_const.sub continuous_id).max continuous_const).mul
      (continuous_const.sub continuous_id))
  have ha0 : a < H 0 := by
    apply ha.trans_eq
    rw [sumS]
    exact sum_congr rfl fun x _ => by simp [b,max_eq_left (hn z x),mul_comm,μ]
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const ch).mem_nhds (show (0:ℝ) ∈ {u | a < H u} from ha0))
  let t := d/2
  have ht := half_pos hd
  have hb : a < H t := hd' (show t ∈ Metric.ball 0 d by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; exact half_lt_self hd)
  have item : ∀ᶠ w in 𝓝 z, ∀ x ∈ s, ∃ U : Set E, U ⊆ win μ x ∧
      atom μ.val x - t ≤ mass (p w).val U ∧ ∀ y ∈ U, b t x ≤ g w y := by
    apply (s.eventually_all).mpr
    intro x hx
    have hx' : x ∈ S μ := (fin μ).mem_toFinset.mp hx
    have ev := continuousAt_const.eventually_lt (hg x hx') (sub_lt_self (g z x) ht)
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp ev
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (win_nhds μ x))
    filter_upwards [hA, Metric.tendsto_nhds.mp hp (min t r) (lt_min ht hr)] with w hw h
    refine ⟨B ∩ win μ x,Set.inter_subset_right,?_,fun y hy =>
      max_le (le_of_lt (hAB (show (w,y) ∈ A ×ˢ B from ⟨hw,hy.1⟩))) (hn w y)⟩
    have h' := (close h).2 {x} (B ∩ win μ x) (by
      intro v hv y hy
      rw [Set.mem_singleton_iff] at hv
      subst v
      apply hr'
      rw [Metric.mem_ball,dist_comm]
      exact lt_of_lt_of_le hy (min_le_right _ _))
    change mass (p z).val {x} - t ≤ _
    linarith [min_le_left t r]
  filter_upwards [item] with w hw
  choose! U hu hρ hu' using hw
  refine hb.trans_le ((sum_le_sum (s:=s) fun x hx =>
    mul_le_mul_of_nonneg_left (hρ x hx) (le_max_right (g z x - t) 0)).trans ?_)
  unfold mass
  simp only [← scale, ← exch]
  apply mono
  intro y _
  by_cases hy : ∃ x ∈ s, y ∈ U x
  · obtain ⟨x,hx,h⟩ := hy
    rw [sum_eq_single_of_mem x hx]
    · simpa only [ite_eq_left h,mul_one] using hu' x hx y h
    intro i hi ne
    have hnot : y ∉ U i := fun e =>
      lt_asymm (hu i hi e x ((fin μ).mem_toFinset.mp hx) ne.symm)
        (hu x hx h i ((fin μ).mem_toFinset.mp hi) ne)
    simp [hnot]
  · push Not at hy
    rw [sum_eq_zero (fun x hx => by simp [hy x hx])]
    exact hn w y
theorem expectAt {p : X → P E} {z : X} (hp : ContinuousAt p z)
    {g : X → E → ℝ} (hn : ∀ w y, 0 ≤ g w y) {C : ℝ} (hc : ∀ w y, g w y ≤ C)
    (hg : ∀ x ∈ S (p z), ContinuousAt (fun u : X × E => g u.1 u.2) (z,x)) :
    ContinuousAt (fun w => p w (g w)) z := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha => lower hp hn hg ha,?_⟩
  intro a ha
  have h := lower hp (g:= fun w y => C - g w y) (fun w y => sub_nonneg.mpr (hc w y))
    (fun x hx => continuousAt_const.sub (hg x hx)) (a:=C-a) (by
      rw [sub,cst];exact sub_lt_sub_left ha _)
  filter_upwards [h] with w hw
  rwa [sub,cst,sub_lt_sub_iff_left] at hw
theorem exp01 {p : X → P E} (hp : Continuous p)
    {g : X → E → ℝ} (hg : Continuous (fun u : X × E => g u.1 u.2))
    (hb : ∀ w y, g w y ∈ Set.Icc (0:ℝ) 1) : Continuous (fun w => p w (g w)) :=
  continuous_iff_continuousAt.mpr fun _ => expectAt hp.continuousAt
    (fun w y => (hb w y).1) (fun w y => (hb w y).2) (fun _ _ => hg.continuousAt)
theorem testL (f : E → ℝ) (hf : Continuous f) (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    Continuous (fun a : P E => a f) :=
  exp01 (p:=id) (g:=fun _ => f) continuous_id (hf.comp continuous_snd) (fun _ => hb)
theorem boundedL (f : E → ℝ) (hf : Continuous f) {c : ℝ} (hc : 0 < c)
    (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) c) :
    Continuous (fun a : P E => a f) := continuous_iff_continuousAt.mpr
  fun _ => expectAt (p:=id) (g:=fun _ => f) continuousAt_id (fun _ y => (hb y).1)
    (fun _ y => (hb y).2) (fun _ _ => (hf.comp continuous_snd).continuousAt)

end KW.R
end

/- Bump -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
theorem bump (s : Finset E) {e : ℝ} (he : 0 < e) :
    ∃ f : E → ℝ, Continuous f ∧ (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ y ∈ s, f y = 1) ∧ (∀ y, 0 < f y → ∃ x ∈ s, dist x y < e) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,continuous_const,fun _ => ⟨le_rfl,zero_le_one⟩, by simp,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf,hb,ht,hd⟩ := ih
    refine ⟨fun y => max (f y) (1-dist x y / e),hf.max
      (continuous_const.sub ((continuous_const.dist continuous_id).div_const _)),?_,?_,?_⟩
    · exact fun y => ⟨(hb y).1.trans (le_max_left _ _),max_le (hb y).2
        (sub_le_self _ (div_nonneg dist_nonneg he.le))⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · simp [max_eq_right (hb y).2]
      dsimp only
      rw [ht y h,max_eq_left (sub_le_self _ (div_nonneg dist_nonneg he.le))]
    · intro y hy
      rcases lt_max_iff.mp hy with h|h
      · obtain ⟨w,hw,ht⟩ := hd _ h
        exact ⟨w,mem_insert_of_mem hw,ht⟩
      exact ⟨x,mem_insert_self _ _,(div_lt_one he).mp (sub_pos.mp h)⟩
theorem weakAt {p : X → P E} {z : X}
    (h : ∀ f : E → ℝ, Continuous f → (∀ y, f y ∈ Set.Icc (0:ℝ) 1) →
      ContinuousAt (fun w => p w f) z) : ContinuousAt p z := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have he' := half_pos he
  have item : ∀ᶠ w in 𝓝 z, ∀ s ∈ (fin (p z)).toFinset.powerset,
      ∃ f : E → ℝ, (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧ (∀ y ∈ s, f y = 1) ∧
        (∀ y, 0 < f y → ∃ x ∈ s, dist x y < e/2) ∧ p z f - e/2 < p w f := by
    apply (Finset.eventually_all _).mpr
    intro s _
    obtain ⟨f,hf,hb,ht,hd⟩ := bump s he'
    exact (continuousAt_const.eventually_lt (h f hf hb) (sub_lt_self _ he')).mono
      fun w hw => ⟨f,hb,ht,hd,hw⟩
  filter_upwards [item] with w hw
  rw [dist_comm]
  refine lt_of_le_of_lt (close' he' ?_) (half_lt_self he)
  intro A B hAB
  obtain ⟨f,hb,ht,hd,hf⟩ := hw ((fin (p z)).toFinset.filter (· ∈ A))
    (mem_powerset.mpr (filter_subset _ _))
  have l : mass (p z).val A ≤ p z f := by
    apply mono
    intro x hx
    split
    · next h => exact (ht x (mem_filter.mpr ⟨(fin _).mem_toFinset.mpr hx,h⟩)).ge
    · exact (hb x).1
  have u : p w f ≤ mass (p w).val B := by
    apply mono
    intro y _
    split
    · exact (hb y).2
    · next g =>
      by_contra! ht'
      obtain ⟨x,hx,hxy⟩ := hd y ht'
      exact g (hAB x (mem_filter.mp hx).2 y hxy)
  linarith

end KW.R
end

/- Reg -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
def kernel (n : ℕ) (x y : E) := max (1 - dist x y / rad n) 0
def test (n : ℕ) (a : P E) (x : E) := min 1 (max (2 - a (kernel n x) / rad n) 0)
def budget (s : I) (n : ℕ) := (s.val/2) * (rad n - rad (n+1))
def fee (s : I) (n : ℕ) (a : P E) := budget s n / max (budget s n) (a (test n a))
def loss (s : I) (a : P E) (n : ℕ) (x : E) := fee s n a * test n a x
def acc (s : I) (a : P E) : ℕ → E → ℝ
  | 0, _ => 0
  | n+1, x => max (acc s a n x) (loss s a n x)
def total (s : I) (a : P E) (x : E) := ⨆ n, acc s a n x
def keep (s : I) (a : P E) (x : E) := 1 - total s a x
theorem rad_dec (n : ℕ) : rad (n+1) < rad n := by
  apply one_div_lt_one_div_of_lt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  simp
theorem bp {s : I} (hs : 0 < s.val) (n : ℕ) : 0 < budget s n :=
  mul_pos (half_pos hs) (sub_pos.mpr (rad_dec n))
theorem bn (s : I) (n : ℕ) : 0 ≤ budget s n :=
  mul_nonneg (div_nonneg s.property.1 zero_le_two) (sub_nonneg.mpr (rad_dec n).le)
theorem k01 (n : ℕ) (x y : E) : kernel n x y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (div_nonneg dist_nonneg (rad_pos _).le)) zero_le_one⟩
theorem t01 (n : ℕ) (a : P E) (x : E) : test n a x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
theorem f01 (s : I) (n : ℕ) (a : P E) : fee s n a ∈ Set.Icc (0:ℝ) 1 := by
  have h := (bn s n).trans (le_max_left _ (a (test n a)))
  refine ⟨div_nonneg (bn _ _) h,?_⟩
  rcases h.eq_or_lt with z|z
  · simp [fee,←z]
  exact (div_le_one z).mpr (le_max_left _ _)
theorem acc01 (s : I) (a : P E) (n : ℕ) (x) : acc s a n x ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ n ih =>
    exact ⟨ih.1.trans (le_max_left _ _),max_le ih.2
      ((mul_le_of_le_one_left (t01 n a x).1 (f01 s n a).2).trans (t01 n a x).2)⟩
theorem domin (s : I) (a : P E) (n : ℕ) (x) : acc s a n x ≤ total s a x :=
  le_ciSup (f:=fun m => acc s a m x) (show BddAbove _ from
    ⟨1,by rintro _ ⟨m,rfl⟩;exact (acc01 _ _ _ _).2⟩) n
theorem total01 (s : I) (a : P E) (x) : total s a x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨domin s a 0 x,ciSup_le fun i => (acc01 _ _ i x).2⟩
theorem keep01 (s : I) (a : P E) (x) : keep s a x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (total01 _ _ _).2,sub_le_self _ (total01 _ _ _).1⟩
theorem fine (a : P E) : ∀ᶠ n in atTop, ∀ x ∈ S a, test n a x = 0 := by
  apply (eventually_all_finite (fin a)).mpr
  intro x hx
  have h : 0 < atom a.val x := hx
  filter_upwards [rad_small (half_pos h)] with n hn
  have e : atom a.val x ≤ a (kernel n x) := by
    apply mono
    intro y _
    split
    · next t =>
        rw [Set.mem_singleton_iff] at t
        simp [kernel,t]
    exact (k01 _ _ _).1
  have k : 2 ≤ a (kernel n x) / rad n := (le_div_iff₀ (rad_pos n)).mpr (by linarith)
  unfold test
  rw [max_eq_right (sub_nonpos.mpr k),min_eq_right zero_le_one]

end KW.R
end

/- Tail -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
theorem lossBound (s : I) (a : P E) (n : ℕ) :
    a (loss s a n) ≤ budget s n := by
  unfold loss fee
  rw [scale]
  have h := (bn s n).trans (le_max_left _ (a (test n a)))
  rcases h.eq_or_lt with z|z
  · simp [← z,bn]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (bn _ _) z.le)).trans
    (div_mul_cancel₀ _ z.ne').le
theorem accStep (s : I) (a : P E) (n : ℕ) :
    a (acc s a (n+1)) ≤ a (acc s a n) + budget s n := by
  apply le_trans _ (add_le_add le_rfl (lossBound s a n))
  rw [← add]
  apply mono
  intro x _
  exact max_le (le_add_of_nonneg_right (mul_nonneg (f01 _ _ _).1 (t01 _ _ _).1))
    (le_add_of_nonneg_left (acc01 _ _ _ _).1)
theorem settled (s : I) (a : P E) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ S a, total s a x = acc s a m x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (fine a)
  refine ⟨N,fun m hm x hx => le_antisymm (ciSup_le fun j => ?_) (domin _ _ _ _)⟩
  induction j with
  | zero => exact (acc01 _ _ _ _).1
  | succ j ih =>
    by_cases q : j < m
    · have h : Monotone (fun i => acc s a i x) :=
        monotone_nat_of_le_succ (fun i => le_max_left _ _)
      exact h q
    rw [acc,loss,hN j (hm.trans (le_of_not_gt q)) x hx,mul_zero]
    exact max_le ih (acc01 _ _ _ _).1
theorem tail (s : I) (a : P E) (n : ℕ) :
    a (total s a) ≤ a (acc s a n) + (s.val/2)*rad n := by
  obtain ⟨N,hN⟩ := settled s a
  have h (m : ℕ) (hm : n ≤ m) :
      a (acc s a m) + s.val/2*rad m ≤ a (acc s a n) + s.val/2*rad n := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have ht := accStep s a m
      unfold budget at ht
      linarith
  rw [cong a (hN (max N n) (le_max_left _ _))]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg s.property.1 zero_le_two) (rad_pos _).le)) (h _ (le_max_right N n))
theorem costBound (s : I) (a : P E) : a (total s a) ≤ s.val/2 := by
  have h := tail s a 0
  have z : acc s a 0 = fun _ => 0 := rfl
  simpa [z,rad] using h
theorem positive (s : I) (a : P E) : 0 < a (keep s a) := by
  unfold keep
  rw [sub,cst]
  linarith [costBound s a,s.property.2]
def T (s : I) (a : P E) : P E := ⟨adjust a.val (keep s a), by
  obtain ⟨_,n,r,rfl⟩ := a
  exact ⟨n,cap_adjust r _ (fun x => (keep01 _ _ x).1) (positive s (row r))⟩⟩
theorem Ssub (s : I) (a : P E) : S (T s a) ⊆ S a := by
  obtain ⟨_,n,r,rfl⟩ := a
  exact fun x hx => support_adjust r _ (fun y => (keep01 _ _ y).1) (positive s (row r)) x hx
theorem Tzero (s : I) (hs : s.val = 0) (a : P E) : T s a = a := by
  apply ext
  intro f
  have z : a (total s a) = 0 := le_antisymm ((costBound s a).trans (by simp [hs]))
    (posE _ fun x _ => (total01 _ _ _).1)
  have h (x) (hx : x ∈ S a) : total s a x = 0 := by
    have h0 := sumS a (total s a)
    rw [z] at h0
    have h' := (sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (le_of_lt ((fin a).mem_toFinset.mp hi)) (total01 s a i).1).mp h0.symm x
        ((fin a).mem_toFinset.mpr hx)
    exact (mul_eq_zero.mp h').resolve_left (ne_of_gt hx)
  change (a (keep s a))⁻¹ * a (fun x => keep s a x * f x) = _
  unfold keep
  rw [sub,cst,z,sub_zero,inv_one,one_mul]
  exact cong a fun x hx => by rw [h x hx,sub_zero,one_mul]

end KW.R
end

/- AccC -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
theorem kernelC (n : ℕ) : Continuous (fun p : E × E => kernel n p.1 p.2) :=
  (continuous_const.sub ((continuous_fst.dist continuous_snd).div_const _)).max continuous_const
theorem localC (n : ℕ) : Continuous (fun p : P E × E => p.1 (kernel n p.2)) :=
  exp01 (g:=fun p => kernel n p.2) continuous_fst
    ((kernelC n).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (fun _ _ => k01 _ _ _)
theorem testC (n : ℕ) : Continuous (fun u : P E × E => test n u.1 u.2) :=
  continuous_const.min ((continuous_const.sub ((localC n).div_const _)).max continuous_const)
theorem penC (n : ℕ) : Continuous (fun a : P E => a (test n a)) :=
  exp01 (g:=test n) continuous_id (testC _) (t01 n)
theorem accAt {s : I} (hs : 0 < s.val) (a : P E) (n : ℕ) (x : E) :
    ContinuousAt (fun p : (I × P E) × E => acc p.1.1 p.1.2 n p.2) ((s,a),x) := by
  induction n with
  | zero => exact continuousAt_const
  | succ n ih =>
    have b : Continuous (fun p : (I × P E) × E => budget p.1.1 n) :=
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).div_const _).mul
        continuous_const
    exact ih.max ((b.continuousAt.div (b.max ((penC n).comp
      (continuous_snd.comp continuous_fst))).continuousAt
        (ne_of_gt ((bp hs n).trans_le (le_max_left _ _)))).mul
          ((testC n).comp ((continuous_snd.comp continuous_fst).prodMk
            continuous_snd)).continuousAt)
theorem amount (s : I) (a : P E) (f : E → ℝ) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    |T s a f - a f| ≤ s.val/2 := by
  let v := a (fun x => keep s a x * f x)
  have p := positive s a
  have ht : T s a f ≤ 1 := bound _ fun x _ => (h x).2
  have hn : 0 ≤ T s a f := posE _ fun x _ => (h x).1
  have e : a (keep s a) * T s a f = v := mul_inv_cancel_left₀ p.ne' _
  have hl : v ≤ a f := mono a fun x _ =>
    mul_le_of_le_one_left (h x).1 (keep01 s a x).2
  have hv : a f - v ≤ a (total s a) := by
    unfold v;rw [← sub]
    exact mono _ fun x _ => by
      rw [keep,sub_mul,one_mul,sub_sub_cancel]
      exact mul_le_of_le_one_right (total01 s a x).1 (h x).2
  have hw : a (keep s a) = 1-a (total s a) := by unfold keep;rw [sub,cst]
  rw [hw] at e
  have t := posE a (f:=total s a) (fun x _ => (total01 _ _ x).1)
  exact abs_le.mpr ⟨by nlinarith [costBound s a],by nlinarith [costBound s a]⟩
theorem TV (s : I) (a : P E) (A : Set E) :
    |mass (T s a).val A - mass a.val A| ≤ s.val/2 :=
  amount s a _ (fun x => by split <;> simp)

end KW.R
end

/- Joint -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
def approxim (n : ℕ) (f : E → ℝ) (p : I × P E) :=
  p.2 (fun x => (1 - acc p.1 p.2 n x)*f x)
def weighted (f : E → ℝ) (p : I × P E) :=
  p.2 (fun x => keep p.1 p.2 x * f x)
theorem absApprox (n : ℕ) (f : E → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (p : I × P E) : |approxim n f p - weighted f p| ≤ rad n := by
  unfold approxim weighted
  rw [← sub]
  have eq (x : E) : (1 - acc p.1 p.2 n x)*f x - keep p.1 p.2 x * f x =
      (total p.1 p.2 x - acc p.1 p.2 n x)*f x := by unfold keep;ring
  simp only [eq]
  rw [abs_of_nonneg (posE p.2 fun x _ =>
    mul_nonneg (sub_nonneg.mpr (domin _ _ _ _)) (hf x).1)]
  refine le_trans (mono p.2 (fun x _ => mul_le_of_le_one_right
    (sub_nonneg.mpr (domin _ _ _ _)) (hf x).2)) ?_
  rw [sub]
  linarith [tail p.1 p.2 n,mul_le_of_le_one_left (rad_pos n).le
    (show p.1.val/2 ≤ 1 by linarith [p.1.property.2])]
theorem weightedC (f : E → ℝ) (hc : Continuous f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (p : I × P E) (hp : 0 < p.1.val) : ContinuousAt (weighted f) p := by
  have c (n : ℕ) : ContinuousAt (approxim n f) p :=
    expectAt (p:=Prod.snd) continuousAt_snd
      (g:=fun u x => (1-acc u.1 u.2 n x)*f x)
      (fun u x => mul_nonneg (sub_nonneg.mpr (acc01 _ _ _ _).2) (hf x).1)
      (C:=1) (fun u x => (mul_le_of_le_one_left (hf x).1
        (sub_le_self _ (acc01 _ _ _ _).1)).trans (hf x).2)
      (fun x _ => (continuousAt_const.sub (accAt hp _ _ _)).mul
        (hc.comp continuous_snd).continuousAt)
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨n,hn⟩ := (rad_small (show 0 < e/3 by linarith)).exists
  filter_upwards [Metric.tendsto_nhds.mp (c n) (rad n) (rad_pos n)] with q hq
  rw [Real.dist_eq] at hq ⊢
  have u := abs_le.mp (absApprox n f hf p)
  have v := abs_le.mp (absApprox n f hf q)
  rw [abs_lt] at hq ⊢
  constructor <;> linarith
theorem evalC (f : E → ℝ) (hc : Continuous f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Continuous (fun p : I × P E => T p.1 p.2 f) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,a⟩
  rcases s.property.1.eq_or_lt with z|z
  · apply Metric.tendsto_nhds.mpr
    intro e he
    have c : Continuous (fun p : I × P E => p.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have h : ∀ᶠ p : I × P E in 𝓝 (s,a), p.1.val < e :=
      c.continuousAt.eventually_lt continuousAt_const (z.symm.trans_lt he)
    filter_upwards [h,Metric.tendsto_nhds.mp ((testL _ hc hf).comp
      (continuous_snd (X:=I))).continuousAt (e/2) (half_pos he)] with p hp hq
    change dist (p.2 f) (a f) < e/2 at hq
    change dist (T p.1 p.2 f) (T s a f) < e
    rw [Tzero s z.symm]
    have m := amount p.1 p.2 f hf
    rw [← Real.dist_eq] at m
    linarith [dist_triangle (T p.1 p.2 f) (p.2 f) (a f)]
  · have c := weightedC (fun _ : E => 1) continuous_const (fun _ =>
      ⟨zero_le_one,le_rfl⟩) (s,a) z
    unfold weighted at c
    simp only [mul_one] at c
    exact (c.inv₀ (positive s a).ne').mul (weightedC _ hc hf (s,a) z)
theorem TC : Continuous (fun u : I × P E => T u.1 u.2) :=
  continuous_iff_continuousAt.mpr fun _ => weakAt fun f hf hb => (evalC f hf hb).continuousAt

end KW.R
end

/- Loc -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
theorem localized {s : I} {a : P E} {U : Set E} (hs : 0 < s.val)
    (ho : IsOpen U) (hu : S a ⊆ U) :
    ∀ᶠ p : I × P E in 𝓝 (s,a), S (T p.1 p.2) ⊆ U := by
  have he : ∀ᶠ n in atTop, ∀ x ∈ S a, Metric.ball x (rad n+rad n) ⊆ U := by
    apply (eventually_all_finite (fin a)).mpr
    intro x hx
    obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu hx))
    exact (rad_small (half_pos hd)).mono fun n h =>
      (Metric.ball_subset_ball (show rad n+rad n ≤ d by linarith)).trans hd'
  obtain ⟨n,hf,hr⟩ := ((fine a).and he).exists
  have zero : a (test n a) = 0 := (cong a hf).trans (cst _ _)
  have cb : Continuous (fun p : I × P E => budget p.1 n) :=
    ((continuous_subtypeVal.comp continuous_fst).div_const _).mul continuous_const
  have h1 : ∀ᶠ p : I × P E in 𝓝 (s,a), p.2 (test n p.2) < budget p.1 n :=
    ((penC n).comp continuous_snd).continuousAt.eventually_lt cb.continuousAt
      (zero.trans_lt (bp hs n))
  filter_upwards [h1,Metric.tendsto_nhds.mp (continuous_snd.tendsto (s,a)) _ (rad_pos n)]
    with p hp hnear
  intro x hx
  by_contra hx'
  let B := Metric.ball x (rad n)
  have hB : mass p.2.val B ≤ rad n := by
    have h := (close (a:=p.2) (b:=a) hnear).1 B ((S a)ᶜ) (by
      intro y hy z hz hza
      exact hx' (hr z hza (Metric.mem_ball'.mpr (by
        rw [dist_comm z x]
        exact (dist_triangle x y z).trans_lt (add_lt_add (Metric.mem_ball'.mp hy) hz)))))
    have z : mass a.val (S a)ᶜ = 0 := (cong a (g:=fun _ => 0)
      (fun _ e => ite_eq_right (fun r => r e))).trans (cst _ _)
    rwa [z,zero_add] at h
  have hK : p.2 (kernel n x) ≤ rad n := by
    refine le_trans (mono p.2 (g:=fun y => if y ∈ B then 1 else 0) ?_) hB
    intro y _
    split
    · exact (k01 _ _ _).2
    · next hj =>
      have hh : 1 ≤ dist x y / rad n :=
        (one_le_div (rad_pos n)).mpr (le_of_not_gt fun h => hj (Metric.mem_ball'.mpr h))
      exact max_le (sub_nonpos.mpr hh) le_rfl
  have t : test n p.2 x = 1 := min_eq_left ((show 1 ≤ 2-p.2 (kernel n x)/rad n by
    linarith [(div_le_one (rad_pos n)).mpr hK]).trans (le_max_left _ _))
  have hb : 0 < budget p.1 n := (posE _ fun y _ => (t01 _ _ y).1).trans_lt hp
  have hfee : fee p.1 n p.2 = 1 := by unfold fee;rw [max_eq_left hp.le,div_self hb.ne']
  have hk : keep p.1 p.2 x = 0 := by
    have l : loss p.1 p.2 n x ≤ total p.1 p.2 x :=
      (le_max_right (acc p.1 p.2 n x) _).trans (domin p.1 p.2 (n+1) x)
    rw [loss,t,hfee,one_mul] at l
    exact sub_eq_zero.mpr (le_antisymm l (total01 _ _ _).2)
  have z : (fun y => keep p.1 p.2 y * (if y ∈ ({x} : Set E) then (1:ℝ) else 0)) =
      fun _ => 0 := by
    funext y;by_cases hy : y = x <;> simp [hy,hk]
  change 0 < (p.2 (keep p.1 p.2))⁻¹ * p.2 (fun y => keep p.1 p.2 y *
    (if y ∈ ({x} : Set E) then (1:ℝ) else 0)) at hx
  rw [z,cst,mul_zero] at hx
  exact lt_irrefl _ hx

theorem natural [MetricSpace X] (f : E → X)
    (hf : ∀ x y, dist (f x) (f y) = dist x y) (s : I) (a : P E) :
    T s (send f a) = send f (T s a) := by
  have testEq (n : ℕ) : test n (send f a) ∘ f = test n a := by
    funext x
    have h : kernel n (f x) ∘ f = kernel n x := by funext y;simp [kernel,hf]
    change min 1 (max (2-a (kernel n (f x) ∘ f)/rad n) 0) = _
    rw [h];rfl
  have accEq (n : ℕ) (x : E) : acc s (send f a) n (f x) = acc s a n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ff : fee s n (send f a) = fee s n a := by
        change budget s n / max (budget s n) (a (test n (send f a) ∘ f)) = _
        rw [testEq];rfl
      have t : test n (send f a) (f x) = test n a x := congrFun (testEq n) x
      rw [acc,acc,ih,loss,loss,ff,t]
  have eq (x) : keep s (send f a) (f x) = keep s a x := by simp only [keep,total,accEq]
  apply ext;intro g
  change (a (keep s (send f a) ∘ f))⁻¹ * a (fun x => keep s (send f a) (f x) * g (f x)) =
    (a (keep s a))⁻¹ * a (fun x => keep s a x * g (f x))
  simp only [Function.comp_def,eq]

end KW.R
end

/- Quot -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X] [TopologicalSpace Y]
structure Q (E : Type u) where
  val : P E
def packQ {n} (r : Row E n) : Q E := ⟨row r⟩
instance : TopologicalSpace (Q E) where
  IsOpen U := ∀ n, IsOpen ((packQ (n:=n)) ⁻¹' U)
  isOpen_univ := fun _ => isOpen_univ
  isOpen_inter _ _ ha hb n := (ha n).inter (hb n)
  isOpen_sUnion s hs n := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht n
theorem QC {f : Q E → X} :
    Continuous f ↔ ∀ n, Continuous (fun r : Row E n => f (packQ r)) :=
  ⟨fun h n => h.comp (Continuous.mk fun _ hU => hU n),
    fun h => Continuous.mk fun _ hU n => hU.preimage (h n)⟩
theorem Qprod [LocallyCompactSpace Y] {g : Q E × Y → X}
    (hg : ∀ n, Continuous (fun p : Row E n × Y => g (packQ p.1,p.2))) :
    Continuous g := by
  have h (a : Q E) : Continuous fun y => g (a,y) := by
    obtain ⟨⟨_,n,r,rfl⟩⟩ := a
    exact (hg n).comp ((continuous_const (y:=r)).prodMk continuous_id)
  let G : Q E → C(Y,X) := fun a => ⟨_,h a⟩
  have hc : Continuous G := by
    apply QC.mpr
    intro n
    exact (ContinuousMap.curry (⟨_,hg n⟩ : C(Row E n × Y,X))).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G,hc⟩
theorem rowTest {n} {f : E → ℝ} (h : Continuous f) :
    Continuous (fun a : Row E n => row a f) :=
  continuous_finsetSum (f:=fun i (r : Row E n) => wt r i * f (pos r i)) univ
    (fun i _ => ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)).mul
      (h.comp ((continuous_apply i).comp (continuous_fst.comp continuous_subtypeVal))))
theorem rowC {n} : Continuous (row (E:=E) (n:=n)) :=
  continuous_iff_continuousAt.mpr fun _ => weakAt fun _ h _ => (rowTest h).continuousAt
theorem QL : Continuous (Q.val (E:=E)) := QC.mpr fun _ => rowC

abbrev Weights (n : ℕ) := {w : Fin n → I // ∑ i, (w i).val = 1}
instance (n : ℕ) : CompactSpace (Weights n) := by
  have c : Continuous (fun w : Fin n → I => ∑ i, (w i).val) :=
    continuous_finsetSum _ fun i _ => continuous_subtypeVal.comp (continuous_apply i)
  exact isCompact_iff_compactSpace.mp (isClosed_eq c continuous_const).isCompact
def display {n : ℕ} (x : Fin n → E) (w : Weights n) : Row E n :=
  ⟨(x,fun i => (w.val i).val),fun i => (w.val i).property.1,w.property⟩
theorem displayC {n : ℕ} {x : X → Fin n → E} (hc : ∀ i, Continuous (fun u => x u i)) :
    Continuous fun p : X × Weights n => display (x p.1) p.2 :=
  ((continuous_pi fun i => (hc i).comp continuous_fst).prodMk
    (continuous_pi fun i => continuous_subtypeVal.comp ((continuous_apply i).comp
      (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _
theorem liftQ {p : X → P E} (hp : Continuous p) {n : ℕ} (x : X → Fin n → E)
    (hc : ∀ i, Continuous (fun u => x u i)) (hs : ∀ u, S (p u) ⊆ Set.range (x u)) :
    Continuous (fun u => Q.mk (p u)) := by
  have h (a : P E) (v : Fin n → E) (t : S a ⊆ Set.range v) :
      ∃ w : Weights n, row (display v w) = a := by
    obtain ⟨_,m,r,rfl⟩ := a
    obtain ⟨i0,h0⟩ := nonempty (row r)
    obtain ⟨k0,_⟩ := t h0
    have hk : ∀ i, ∃ k, wt r i ≠ 0 → v k = pos r i := by
      intro i
      by_cases hi : wt r i = 0
      · exact ⟨k0,fun he => (he hi).elim⟩
      obtain ⟨k,hk⟩ := t (show pos r i ∈ S (row r) from
        (lt_of_le_of_ne (nn r i) (Ne.symm hi)).trans_le (wt_le_atom r i))
      exact ⟨k,fun _ => hk⟩
    choose c hcc using hk
    let w := fun k => ∑ i, if c i = k then wt r i else 0
    have hw : valid w := by
      constructor
      · exact fun k => sum_nonneg fun i _ => by split <;> simp [nn]
      · unfold w;rw [sum_comm];simpa using norm r
    let d : Row E n := ⟨(v,w),hw⟩
    refine ⟨⟨fun i => ⟨w i,hw.1 i,one d i⟩,hw.2⟩,ext ?_⟩
    intro g
    change ∑ k, w k * g (v k) = ∑ i, wt r i * g (pos r i)
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : wt r i = 0
    · simp [hi]
    · simp [hcc i hi]
  apply continuous_iff_isClosed.mpr
  intro C hC
  let d (u : X × Weights n) := display (x u.1) u.2
  have cd : Continuous d := displayC hc
  have cq : Continuous (packQ (E:=E) (n:=n)) := Continuous.mk fun _ hU => hU n
  have k := (isClosed_eq (rowC.comp cd) (hp.comp continuous_fst)).inter
    (hC.preimage (cq.comp cd))
  convert isClosedMap_fst_of_compactSpace _ k using 1
  ext u
  constructor
  · intro hu
    obtain ⟨w,hw⟩ := h _ _ (hs u)
    exact ⟨(u,w),⟨hw,show Q.mk (row (display (x u) w)) ∈ C by rw [hw];exact hu⟩,rfl⟩
  · rintro ⟨⟨u,w⟩,⟨e,hc'⟩,rfl⟩
    change row (d (u,w)) = p u at e
    change Q.mk (p u) ∈ C
    rw [←e];exact hc'
theorem TQ : Continuous (fun u : Q E × I => Q.mk (T u.2 u.1.val)) := by
  apply Qprod
  intro n
  apply liftQ (p:=fun p : Row E n × I => T p.2 (row p.1))
    (TC.comp (continuous_snd.prodMk (rowC.comp continuous_fst))) (fun p => pos p.1)
    (fun i => (continuous_apply i).comp (continuous_fst.comp
      (continuous_subtypeVal.comp continuous_fst)))
  intro p y hy
  obtain ⟨i,hi,_⟩ := atom_index p.1 (Ssub _ _ hy)
  exact ⟨i,hi⟩

end KW.R
end

/- Moment -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
theorem boundedAt (a : P E) (f : E → ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ S a, f x < b := by
  obtain ⟨b,hb⟩ := ((fin a).image f).bddAbove
  exact ⟨max 1 (b+1),lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx =>
    lt_of_lt_of_le (lt_add_of_le_of_pos (hb ⟨x,hx,rfl⟩) one_pos) (le_max_right _ _)⟩
theorem momentAt {p : X → P E} {s : X → I} {z : X} (hp : ContinuousAt p z)
    (hs : ContinuousAt s z) {f : E → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (h : 0 < (s z).val ∨ ContinuousAt (fun w => p w f) z) :
    ContinuousAt (fun w => T (s w) (p w) f) z := by
  have ct : ContinuousAt (fun w => T (s w) (p w)) z :=
    TC.continuousAt.comp (hs.prodMk hp)
  rcases (s z).property.1.eq_or_lt with hz|hz
  · have hm := h.resolve_left (not_lt.mpr hz.ge)
    apply tendsto_order.mpr
    refine ⟨fun _ ht => lower ct (g:=fun _ => f) (fun _ => hn)
      (fun _ _ => (hf.comp continuous_snd).continuousAt) ht,?_⟩
    intro a ha
    change T (s z) (p z) f < a at ha
    rw [Tzero _ hz.symm] at ha
    have ha' := (posE _ (fun x _ => hn x)).trans_lt ha
    have c : ContinuousAt (fun w => (1-(s w).val/2)*a) z :=
      (continuousAt_const.sub ((continuous_subtypeVal.continuousAt.comp hs).div_const
        _)).mul continuousAt_const
    filter_upwards [hm.eventually_lt c (by simpa [←hz] using ha)] with w hw
    change (p w (keep (s w) (p w)))⁻¹ * p w (fun x => keep (s w) (p w) x * f x) < a
    apply (inv_mul_lt_iff₀ (positive _ _)).mpr
    refine lt_of_le_of_lt (mono (p w) (fun x _ => mul_le_of_le_one_left
      (hn x) (keep01 _ _ x).2)) (hw.trans_le ?_)
    apply mul_le_mul_of_nonneg_right _ ha'.le
    unfold keep;rw [sub,cst]
    exact sub_le_sub_left (costBound _ _) _
  · obtain ⟨b,hb,hb'⟩ := boundedAt (p z) f
    have hc := (boundedL (fun x => min (f x) b) (hf.min continuous_const) hb
      (fun y => ⟨le_min (hn y) hb.le,min_le_right _ _⟩)).continuousAt.comp ct
    have ev := ((hs.prodMk hp).tendsto.eventually
      (localized (a:=p z) (U:={x | f x < b}) hz (isOpen_lt hf continuous_const)
        (fun _ hx => hb' _ hx)))
    apply hc.congr
    filter_upwards [ev] with w hw
    exact cong _ fun x hx => min_eq_left (le_of_lt (hw hx))
structure W (g : E → ℝ) where
  val : P E
def graph {g : E → ℝ} (w : W g) : P E × ℝ := (w.val,w.val g)
instance {g : E → ℝ} : TopologicalSpace (W g) := TopologicalSpace.induced graph inferInstance
theorem WC {g : E → ℝ} {p : X → W g} :
    Continuous p ↔ Continuous (fun x => (p x).val) ∧ Continuous (fun x => (p x).val g) := by
  rw [continuous_induced_rng]
  exact ⟨fun h => ⟨h.fst,h.snd⟩,fun h => h.1.prodMk h.2⟩
theorem WL {g : E → ℝ} : Continuous (fun w : W g => w.val) := (WC.mp continuous_id).1
theorem momentC {g : E → ℝ} : Continuous (fun w : W g => w.val g) := (WC.mp continuous_id).2
theorem QW {g : E → ℝ} (hg : Continuous g) : Continuous (fun a : Q E => W.mk (g:=g) a.val) :=
  WC.mpr ⟨QL, QC.mpr fun _ => rowTest hg⟩
theorem TW {g : E → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    Continuous (fun u : I × W g => W.mk (g:=g) (T u.1 u.2.val)) :=
  WC.mpr ⟨TC.comp (continuous_fst.prodMk (WL.comp continuous_snd)),
    continuous_iff_continuousAt.mpr fun _ => momentAt (p:=fun u : I × W g => u.2.val)
      (s:=Prod.fst) (WL.comp continuous_snd).continuousAt continuous_fst.continuousAt
      hg hn (Or.inr (momentC.comp continuous_snd).continuousAt)⟩
theorem Tplus {g : E → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {s : I} (hs : 0 < s.val) (a : P E) :
    ContinuousAt (fun u : I × P E => W.mk (g:=g) (T u.1 u.2)) (s,a) := by
  have hi : IsInducing (graph (g:=g)) := ⟨rfl⟩
  apply hi.tendsto_nhds_iff.mpr
  exact (TC.tendsto (s,a)).prodMk_nhds (momentAt (p:=Prod.snd) (s:=Prod.fst)
    continuousAt_snd continuousAt_fst hg hn (Or.inl hs)).tendsto
structure Regular (E : Type u) [MetricSpace E] (t : I → P E → P E) : Prop where
  joint : Continuous (fun u : I × P E => t u.1 u.2)
  quotient : Continuous (fun u : Q E × I => Q.mk (t u.2 u.1.val))
  starts : ∀ s : I, s.val = 0 → ∀ a, t s a = a
  decreases : ∀ s a, S (t s a) ⊆ S a
  cost : ∀ s a (A : Set E), |mass (t s a).val A - mass a.val A| ≤ s.val / 2
  equivariant : ∀ f : E → E, (∀ x y, dist (f x) (f y) = dist x y) →
    ∀ s a, t s (send f a) = send f (t s a)
  localizes : ∀ s : I, 0 < s.val → ∀ (a : P E) (U : Set E), IsOpen U → S a ⊆ U →
    ∀ᶠ u : I × P E in 𝓝 (s,a), S (t u.1 u.2) ⊆ U
  moments : ∀ f : E → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
    Continuous (fun u : I × W f => W.mk (g:=f) (t u.1 u.2.val)) ∧
    ∀ s : I, 0 < s.val → ∀ a, ContinuousAt (fun u : I × P E => W.mk (g:=f) (t u.1 u.2)) (s,a)
theorem regularization : ∃ t : I → P E → P E, Regular E t :=
  ⟨T,TC,TQ,Tzero,Ssub,TV,natural,fun _ h _ _ ho hu => localized h ho hu,
    fun _ hf hn => ⟨TW hf hn,fun _ hs => Tplus hf hn hs⟩⟩

end KW.R
end

#print axioms KW.R.fin
#print axioms KW.R.exp_sum
#print axioms KW.R.sumS
#print axioms KW.R.mono
#print axioms KW.R.cong
#print axioms KW.R.cst
#print axioms KW.R.add
#print axioms KW.R.sub
#print axioms KW.R.scale
#print axioms KW.R.exch
#print axioms KW.R.posE
#print axioms KW.R.bound
#print axioms KW.R.nonempty
#print axioms KW.R.ext
#print axioms KW.R.sendS
#print axioms KW.R.Llt
#print axioms KW.R.Lnear
#print axioms KW.R.Lnn
#print axioms KW.R.Lsym
#print axioms KW.R.atomComp
#print axioms KW.R.close
#print axioms KW.R.reflSide
#print axioms KW.R.close'
#print axioms KW.R.win_nhds
#print axioms KW.R.lower
#print axioms KW.R.expectAt
#print axioms KW.R.exp01
#print axioms KW.R.testL
#print axioms KW.R.boundedL
#print axioms KW.R.bump
#print axioms KW.R.weakAt
#print axioms KW.R.rad_dec
#print axioms KW.R.bp
#print axioms KW.R.bn
#print axioms KW.R.k01
#print axioms KW.R.t01
#print axioms KW.R.f01
#print axioms KW.R.acc01
#print axioms KW.R.domin
#print axioms KW.R.total01
#print axioms KW.R.keep01
#print axioms KW.R.fine
#print axioms KW.R.lossBound
#print axioms KW.R.accStep
#print axioms KW.R.settled
#print axioms KW.R.tail
#print axioms KW.R.costBound
#print axioms KW.R.positive
#print axioms KW.R.Ssub
#print axioms KW.R.Tzero
#print axioms KW.R.kernelC
#print axioms KW.R.localC
#print axioms KW.R.testC
#print axioms KW.R.penC
#print axioms KW.R.accAt
#print axioms KW.R.amount
#print axioms KW.R.TV
#print axioms KW.R.absApprox
#print axioms KW.R.weightedC
#print axioms KW.R.evalC
#print axioms KW.R.TC
#print axioms KW.R.localized
#print axioms KW.R.natural
#print axioms KW.R.QC
#print axioms KW.R.Qprod
#print axioms KW.R.rowTest
#print axioms KW.R.rowC
#print axioms KW.R.QL
#print axioms KW.R.displayC
#print axioms KW.R.liftQ
#print axioms KW.R.TQ
#print axioms KW.R.boundedAt
#print axioms KW.R.momentAt
#print axioms KW.R.WC
#print axioms KW.R.WL
#print axioms KW.R.momentC
#print axioms KW.R.QW
#print axioms KW.R.TW
#print axioms KW.R.Tplus
#print axioms KW.R.regularization
