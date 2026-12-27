import KWRegular
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/- WA -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}

namespace Transport
variable [MetricSpace E] [TopologicalSpace X]

abbrev atoms (a : P E) := (fin a).toFinset
def Plan (a b : P E) (k : E → E → ℝ) : Prop :=
  (∀ i ∈ atoms a, ∀ y ∈ S b, 0 ≤ k i y) ∧
  (∀ y ∈ S b, ∑ i ∈ atoms a, k i y = 1) ∧
  (∀ i ∈ atoms a, b (k i) = atom a.val i)
def price (a b : P E) (k c : E → E → ℝ) :=
  b fun y => ∑ i ∈ atoms a, k i y * c i y
def Small (a b : P E) (c : E → E → ℝ) (e : ℝ) :=
  ∃ k, Plan a b k ∧ price a b k c < e
def Approach (p : X → P E) (z : X) (c : E → E → ℝ) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ w in 𝓝 z, Small (p z) (p w) c e
theorem avgRead {a b : P E} {k : E → E → ℝ} (h : Plan a b k) (f : E → ℝ) :
    b (fun y => ∑ i ∈ atoms a, k i y * f i) = a f := by
  rw [exch, sumS a]
  apply sum_congr rfl
  intro i hi
  simp only [show (fun y => k i y * f i) = fun y => f i * k i y from funext fun _ => mul_comm _ _,
    scale,h.2.2 i hi,mul_comm]
theorem estimate {a b : P E} {k c : E → E → ℝ} (h : Plan a b k)
    (f : E → ℝ) (e R : ℝ) (h0 : ∀ i ∈ atoms a, ∀ y,
       |f y - f i| ≤ e + R * c i y) :
    |b f - a f| ≤ e + R * price a b k c := by
  rw [← avgRead h f,← sub,price,← scale b,← cst b e,← add]
  have hb : ∀ y ∈ S b, |f y - ∑ i ∈ atoms a, k i y * f i| ≤
      e + R * ∑ i ∈ atoms a, k i y * c i y := by
    intro y hy
    have q := h.2.1 y hy
    have eq₁ : f y - ∑ i ∈ atoms a, k i y * f i =
        ∑ i ∈ atoms a, k i y * (f y - f i) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,q,one_mul]
    have eq₂ : e + R * ∑ i ∈ atoms a, k i y * c i y =
        ∑ i ∈ atoms a, k i y * (e + R * c i y) := by
      simp only [mul_add,sum_add_distrib,← sum_mul,q,one_mul]
      rw [mul_sum]
      exact congrArg (e + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
    rw [eq₁,eq₂]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_of_nonneg (h.1 i hi y hy)]
    exact mul_le_mul_of_nonneg_left (h0 i hi y) (h.1 i hi y hy)
  apply abs_le.mpr
  refine ⟨?_,mono b fun y hy => (abs_le.mp (hb y hy)).2⟩
  have h' := mono b (f:=fun y => (-1) * (e + R * ∑ i ∈ atoms a, k i y * c i y))
    (g:=fun y => f y - ∑ i ∈ atoms a, k i y * f i)
    (fun y hy => by rw [neg_one_mul];exact (abs_le.mp (hb y hy)).1)
  rwa [scale,neg_one_mul] at h'
theorem readC {c : E → E → ℝ} {p : X → P E} {z : X} (h : Approach p z c)
    {f : E → ℝ} (hc : ∀ x, ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
      ∀ y, |f y - f x| ≤ e + C * c x y) (hn : ∀ x y, 0 ≤ c x y) :
    ContinuousAt (fun w => p w f) z := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  choose C hC hCf using fun x => hc x (e/2) (half_pos he)
  have hs : (atoms (p z)).Nonempty := by
    obtain ⟨x,hx⟩ := nonempty (p z)
    exact ⟨x,(fin (p z)).mem_toFinset.mpr hx⟩
  obtain ⟨i,_,hi⟩ := exists_max_image (atoms (p z)) C hs
  filter_upwards [h (e / 2 / C i) (div_pos (half_pos he) (hC i))] with w hw
  obtain ⟨k,hk,hl⟩ := hw
  rw [Real.dist_eq]
  refine (estimate hk f (e/2) (C i) (fun j hj y =>
    (hCf j y).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (hi j hj) (hn j y)) _))).trans_lt ?_
  linarith [(lt_div_iff₀ (hC i)).mp hl]

end Transport
end KW.R
end

/- WB -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}

namespace Transport
variable [MetricSpace E] [TopologicalSpace X]

structure Gauge (r : ℝ → ℝ) : Prop where
  zero : r 0 = 0
  pos : ∀ t, 0 < t → 0 < r t
  inc : ∀ a b, 0 ≤ a → a ≤ b → r a ≤ r b
  double : ∃ B : ℝ, 0 < B ∧ ∀ t, 0 ≤ t → r (2*t) ≤ B * r t
  cont : Continuous r
variable {r : ℝ → ℝ}
def cost (r : ℝ → ℝ) (x y : E) := r (dist x y)
theorem costNN (hr : Gauge r) (x y : E) : 0 ≤ cost r x y :=
  hr.zero.ge.trans (hr.inc 0 _ le_rfl dist_nonneg)
theorem costC (hr : Gauge r) (x : E) : Continuous (cost r x) :=
  hr.cont.comp (continuous_const.dist continuous_id)
theorem quasi (hr : Gauge r) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y z : E, cost r x y ≤ B * (cost r x z + cost r z y) := by
  obtain ⟨B,hB,h⟩ := hr.double
  refine ⟨B,hB,fun x y z => ?_⟩
  rcases le_total (dist x z) (dist z y) with t|t
  · exact (hr.inc _ (2 * dist z y) dist_nonneg (by linarith [dist_triangle x z y])).trans
      ((h _ dist_nonneg).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (costNN hr x z)) hB.le))
  · exact (hr.inc _ (2 * dist x z) dist_nonneg (by linarith [dist_triangle x z y])).trans
      ((h _ dist_nonneg).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (costNN hr z y)) hB.le))
theorem modulus (hr : Gauge r) (f : E → ℝ) (hf : Continuous f) (x : E)
    (h : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ y, |f y - f x| ≤ A + B * cost r x y)
    (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, |f y - f x| ≤ e + C * cost r x y := by
  obtain ⟨A,B,hA,hB,hf'⟩ := h
  obtain ⟨d,hd,hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=x)) e he
  have hr' := hr.pos d hd
  let C := (A+1)/r d + B
  have ht : 0 < C := add_pos_of_pos_of_nonneg
    (div_pos (add_pos_of_nonneg_of_pos hA one_pos) hr') hB
  refine ⟨C,ht,fun y => ?_⟩
  rcases lt_or_ge (dist y x) d with hy|hy
  · have hy' := hδ hy
    rw [Real.dist_eq] at hy'
    exact hy'.le.trans (le_add_of_nonneg_right (mul_nonneg ht.le (costNN hr x y)))
  · rw [dist_comm] at hy
    have t := mul_le_mul_of_nonneg_left (hr.inc _ _ hd.le hy)
      (div_pos (add_pos_of_nonneg_of_pos hA one_pos) hr').le
    rw [div_mul_cancel₀ _ hr'.ne'] at t
    apply (hf' y).trans
    unfold C cost
    linarith
variable {p : X → P E} {z : X}
theorem weakOfCost (hr : Gauge r) (h : Approach p z (cost r)) :
    ContinuousAt p z := by
  apply weakAt
  intro f hf hb
  apply readC h _ (costNN hr)
  intro x
  apply modulus hr f hf x
  refine ⟨1,0,zero_le_one,le_rfl,fun y => ?_⟩
  rw [zero_mul,add_zero]
  exact abs_le.mpr ⟨by linarith [(hb y).1,(hb x).2],by linarith [(hb x).1,(hb y).2]⟩
theorem momentOfCost (hr : Gauge r) (h : Approach p z (cost r)) (o : E) :
    ContinuousAt (fun x => p x (cost r o)) z := by
  apply readC h _ (costNN hr)
  intro x
  apply modulus hr _ (costC hr o) x
  obtain ⟨B,hB,hb⟩ := quasi (E:=E) hr
  have ht := costNN hr o x
  refine ⟨B * cost r o x + cost r o x,B,add_nonneg (mul_nonneg hB.le ht) ht,hB.le,fun y => ?_⟩
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg hB.le ht,mul_nonneg hB.le (costNN hr x y),costNN hr o y]
  · linarith [hb o y x]

end Transport
end KW.R
end

/- WCp -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}

namespace Transport
variable [MetricSpace E] [TopologicalSpace X]

theorem weights (a : P E) :
    ∃ u : E → E → ℝ, (∀ i, Continuous (u i)) ∧
      (∀ i y, u i y ∈ Set.Icc (0:ℝ) 1) ∧ (∀ y, ∑ i ∈ atoms a, u i y ≤ 1) ∧
      (∀ i ∈ atoms a, ∀ j ∈ S a, u i j = if j = i then 1 else 0) := by
  choose d hd hs using fun i => Metric.mem_nhds_iff.mp (win_nhds a i)
  choose u hu hb ht hl using fun i => bump {i} (hd i)
  have hw (i y) (hy : 0 < u i y) : y ∈ win a i := by
    obtain ⟨x,hx,h⟩ := hl i y hy
    rw [mem_singleton] at hx
    subst x
    exact hs i (Metric.mem_ball.mpr (by rwa [dist_comm]))
  refine ⟨u,hu,hb,?_,?_⟩
  · intro y
    by_cases h : ∃ i ∈ atoms a, 0 < u i y
    · obtain ⟨i,hi,hy⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · exact (hb i y).2
      intro j hj ne
      refine le_antisymm (le_of_not_gt fun t => ?_) (hb j y).1
      exact lt_asymm (hw j y t i ((fin a).mem_toFinset.mp hi) ne.symm)
        (hw i y hy j ((fin a).mem_toFinset.mp hj) ne)
    · push Not at h
      exact (sum_nonpos fun i hi => h i hi).trans zero_le_one
  · intro i _ j hj
    split
    · next e => exact ht i j (mem_singleton.mpr e)
    · next ne =>
        refine le_antisymm (le_of_not_gt fun t => ?_) (hb i j).1
        have h := hw i j t j hj ne
        rw [dist_self] at h
        exact not_lt.mpr dist_nonneg h
theorem atomsOne (a : P E) : ∑ i ∈ atoms a, atom a.val i = 1 := by
  have h := sumS a (fun _ => 1)
  rw [cst] at h
  simpa only [mul_one] using h.symm
theorem complete (a b : P E) (u : E → E → ℝ)
    (h0 : ∀ i y, 0 ≤ u i y) (h1 : ∀ y, ∑ i ∈ atoms a, u i y < 1)
    (h2 : ∀ i ∈ atoms a, b (u i) < atom a.val i) :
    ∃ k, Plan a b k ∧ ∀ i ∈ atoms a, ∀ y, u i y ≤ k i y := by
  let v := fun y => 1 - ∑ i ∈ atoms a, u i y
  let d := fun i => atom a.val i - b (u i)
  have eq : b v = ∑ i ∈ atoms a, d i := by
    unfold v d
    rw [sub,cst,exch,sum_sub_distrib,atomsOne]
  have hv : 0 < b v := by
    rw [eq]
    obtain ⟨i,hi⟩ := nonempty a
    exact sum_pos (fun j hj => sub_pos.mpr (h2 j hj)) ⟨i,(fin a).mem_toFinset.mpr hi⟩
  let k := fun i y => u i y + (d i / b v) * v y
  have he : ∀ i ∈ atoms a, ∀ y, u i y ≤ k i y :=
    fun i hi y => le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (sub_nonneg.mpr (h2 i hi).le) hv.le) (sub_nonneg.mpr (h1 y).le))
  refine ⟨k,⟨fun i hi y _ => (h0 i y).trans (he i hi y),?_,?_⟩,he⟩
  · intro y _
    unfold k
    rw [sum_add_distrib,← sum_mul,show (∑ i ∈ atoms a, d i / b v) = b v / b v by
      simp only [div_eq_mul_inv,← sum_mul,← eq],div_self hv.ne',one_mul]
    unfold v
    ring
  · intro i _
    unfold k
    rw [add,scale,div_mul_cancel₀ _ hv.ne']
    unfold d
    ring
def saving (a : P E) (u c : E → E → ℝ) (D : E → ℝ) :=
  fun y => ∑ i ∈ atoms a, u i y * (D y - c i y)
theorem upper (a b : P E) (u c : E → E → ℝ) (D : E → ℝ)
    (hd : ∀ i ∈ atoms a, ∀ y, c i y ≤ D y)
    (h0 : ∀ i y, 0 ≤ u i y) (h1 : ∀ y, ∑ i ∈ atoms a, u i y < 1)
    (h2 : ∀ i ∈ atoms a, b (u i) < atom a.val i)
    (e : ℝ) (he : b D - e < b (saving a u c D)) : Small a b c e := by
  obtain ⟨k,hk,h⟩ := complete a b u h0 h1 h2
  refine ⟨k,hk,?_⟩
  have hi : b (saving a u c D) ≤ b (saving a k c D) :=
    mono _ fun y _ => sum_le_sum fun i t =>
      mul_le_mul_of_nonneg_right (h i t y) (sub_nonneg.mpr (hd i t y))
  have eq : b (saving a k c D) = b D - price a b k c := by
    rw [price,← sub]
    apply cong
    intro y hy
    simp only [saving,mul_sub,sum_sub_distrib,← sum_mul,hk.2.1 y hy,one_mul]
  linarith

end Transport
end KW.R
end

/- WD -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}

namespace Transport
variable [MetricSpace E] [TopologicalSpace X]

theorem chooseFrac (a e : ℝ) (he : 0 < e) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ a - e < q * a := by
  have h : ∀ᶠ q in 𝓝 (1:ℝ), a - e < q * a :=
    continuousAt_const.eventually_lt (continuousAt_id.mul continuousAt_const)
      (by simpa using sub_lt_self a he)
  obtain ⟨d,hd,ht⟩ := Metric.mem_nhds_iff.mp h
  let t := min d 1 / 2
  have h0 := half_pos (lt_min hd one_pos)
  have h1 : t < min d 1 := half_lt_self (lt_min hd one_pos)
  refine ⟨1-t,sub_nonneg.mpr (h1.le.trans (min_le_right _ _)),sub_lt_self _ h0,ht ?_⟩
  change dist (1 - t) (1 : ℝ) < d
  rw [Real.dist_eq,show (1 : ℝ) - t - 1 = -t by ring,abs_neg,abs_of_pos h0]
  exact h1.trans_le (min_le_left _ _)
theorem upperCost {p : X → P E} {z : X} (hp : ContinuousAt p z)
    (c : E → E → ℝ) (hc : ∀ i, Continuous (c i)) (hz : ∀ i, c i i = 0)
    (D : E → ℝ) (hd : ∀ i ∈ atoms (p z), ∀ y, c i y ≤ D y)
    (hD : Continuous D) (hD' : ContinuousAt (fun w => p w D) z) :
    Approach p z c := by
  intro e he
  let a := p z
  obtain ⟨q,hq,hq',ht⟩ := chooseFrac (a D) _ he
  obtain ⟨u,hu,hb,hle,hu'⟩ := weights a
  let v := fun i y => q * u i y
  have cv (i) : Continuous (v i) := continuous_const.mul (hu i)
  have hv (i y) : 0 ≤ v i y := mul_nonneg hq (hb i y).1
  have hv1 (y) : ∑ i ∈ atoms a, v i y < 1 := by
    unfold v
    rw [← mul_sum]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hq (hle y)) hq'
  have hm : ∀ᶠ w in 𝓝 z, ∀ i ∈ atoms a, p w (v i) < atom a.val i := by
    apply (Finset.eventually_all _).mpr
    intro i hi
    have cp : ContinuousAt (fun w => p w (v i)) z :=
      (testL _ (cv i) (fun y => ⟨hv i y,(mul_le_of_le_one_right hq (hb i y).2).trans
        hq'.le⟩)).continuousAt.comp hp
    apply cp.eventually_lt continuousAt_const
    change a (v i) < atom a.val i
    have h : a (v i) = q * atom a.val i := by
      unfold v
      rw [scale]
      exact congrArg (q * ·) (cong a fun j hj => hu' i hi j hj)
    rw [h]
    exact mul_lt_of_lt_one_left ((fin a).mem_toFinset.mp hi) hq'
  let g := saving a v c D
  have cg : Continuous g := continuous_finsetSum _ fun i _ => (cv i).mul (hD.sub (hc i))
  have gn (y) : 0 ≤ g y :=
    sum_nonneg fun i hi => mul_nonneg (hv i y) (sub_nonneg.mpr (hd i hi y))
  have eq : a g = q * a D := by
    rw [← scale]
    apply cong
    intro j hj
    unfold g saving
    have hj' := (fin a).mem_toFinset.mpr hj
    rw [sum_eq_single_of_mem j hj']
    · simp [v,hu' _ hj' _ hj,hz]
    intro i hi ne
    simp [v,hu' _ hi _ hj,ne.symm]
  obtain ⟨l,hl,hl'⟩ := exists_between (ht.trans_eq eq.symm)
  have hgt := lower hp (g:=fun _ => g) (fun _ => gn)
    (fun _ _ => (cg.comp continuous_snd).continuousAt) hl'
  have hlt := (hD'.sub (continuousAt_const (y:=e))).eventually_lt continuousAt_const hl
  filter_upwards [hm,hgt,hlt] with w h1 h2 h3
  exact upper a (p w) v c D hd hv hv1 h1 e (lt_trans h3 h2)
variable {r : ℝ → ℝ}
theorem costOfMoment (hr : Gauge r) {p : X → P E} {z : X}
    (hp : ContinuousAt p z) (o : E) (hm : ContinuousAt (fun w => p w (cost r o)) z) :
    Approach p z (cost r) := by
  obtain ⟨B,hB,hb⟩ := quasi (E:=E) hr
  have h : (atoms (p z)).Nonempty := by
    obtain ⟨i,hi⟩ := nonempty (p z)
    exact ⟨i,(fin _).mem_toFinset.mpr hi⟩
  obtain ⟨j,_,hj⟩ := exists_max_image _ (fun i => cost r i o) h
  let D := fun y => B * (cost r j o + cost r o y)
  apply upperCost hp _ (costC hr) (fun i => by simp [cost,hr.zero]) D
  · intro i hi y
    exact (hb i y o).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hj i hi) _) hB.le)
  · exact continuous_const.mul (continuous_const.add (costC hr o))
  · have hD : (fun w => p w D) = fun w => B * (cost r j o + p w (cost r o)) := by
      funext w;unfold D;rw [scale,add,cst]
    rw [hD]
    exact continuousAt_const.mul (continuousAt_const.add hm)
theorem costAt (hr : Gauge r) (o : E) {p : X → P E} {z : X} :
    ContinuousAt (fun w => W.mk (g:=cost r o) (p w)) z ↔ Approach p z (cost r) := by
  have i : IsInducing (graph (g:=cost r o)) := ⟨rfl⟩
  constructor
  · intro h
    exact costOfMoment hr (WL.continuousAt.comp h) o (momentC.continuousAt.comp h)
  · intro h
    exact i.tendsto_nhds_iff.mpr ((weakOfCost hr h).tendsto.prodMk_nhds
      (momentOfCost hr h o).tendsto)

end Transport
end KW.R
end

/- WE -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}

namespace Transport
variable [MetricSpace E] [TopologicalSpace X]

def opt (a b : P E) (c : E → E → ℝ) :=
  sInf {d : ℝ | ∃ k, Plan a b k ∧ price a b k c = d}
theorem priceNN {a b : P E} {k c : E → E → ℝ} (hk : Plan a b k)
    (hn : ∀ i y, 0 ≤ c i y) : 0 ≤ price a b k c :=
  posE _ fun y hy => sum_nonneg fun i hi => mul_nonneg (hk.1 i hi y hy) (hn _ _)
theorem independent (a b : P E) : Plan a b (fun i _ => atom a.val i) :=
  ⟨fun i hi _ _ => le_of_lt ((fin a).mem_toFinset.mp hi),fun _ _ => atomsOne a,fun _ _ => cst _ _⟩
theorem optSmall (a b : P E) {c : E → E → ℝ} (hn : ∀ i y, 0 ≤ c i y) (e : ℝ) :
    opt a b c < e ↔ Small a b c e := by
  let D := {d : ℝ | ∃ k, Plan a b k ∧ price a b k c = d}
  have ne : D.Nonempty := ⟨_,_,independent a b,rfl⟩
  have bd : BddBelow D := ⟨0,by rintro _ ⟨k,hk,rfl⟩;exact priceNN hk hn⟩
  change sInf D < e ↔ _
  constructor
  · intro h
    by_contra he
    apply not_le.mpr h
    apply le_csInf ne
    rintro d ⟨k,hk,rfl⟩
    exact le_of_not_gt fun t => he ⟨k,hk,t⟩
  · rintro ⟨k,hk,h⟩
    exact (csInf_le bd (show price a b k c ∈ D from ⟨k,hk,rfl⟩)).trans_lt h
theorem optNonneg (a b : P E) {c : E → E → ℝ} (hn : ∀ i y, 0 ≤ c i y) :
    0 ≤ opt a b c := by
  apply le_of_not_gt
  intro h
  obtain ⟨k,hk,ht⟩ := (optSmall a b hn 0).mp h
  exact not_lt.mpr (priceNN hk hn) ht
variable {r : ℝ → ℝ}
theorem costOpen (hr : Gauge r) (o : E) (U : Set (W (cost r o))) :
    IsOpen U ↔ ∀ a ∈ U, ∃ e : ℝ, 0 < e ∧ ∀ b : W (cost r o),
      opt a.val b.val (cost r) < e → b ∈ U := by
  constructor
  · intro h a ha
    by_contra! bad
    have hchoose (t : ℝ) : ∃ b : W (cost r o), (t = 0 → b = a) ∧
        (t ≠ 0 → opt a.val b.val (cost r) < |t| ∧ b ∉ U) := by
      by_cases ht : t = 0
      · exact ⟨a,fun _ => rfl,fun hn => (hn ht).elim⟩
      obtain ⟨b,hb,hb'⟩ := bad _ (abs_pos.mpr ht)
      exact ⟨b,fun h => (ht h).elim, fun _ => ⟨hb,hb'⟩⟩
    choose p hp hbad using hchoose
    have p0 := hp 0 rfl
    have cc : ContinuousAt p 0 := by
      apply (costAt hr o (p:=fun t => (p t).val)).mpr
      intro e he
      have hself : Small a.val a.val (cost r) e :=
        ((costOfMoment hr (continuousAt_const (x:=(0:ℝ)) (y:=a.val)) o
          continuousAt_const) e he).self_of_nhds
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with t ht
      rw [p0]
      by_cases h0 : t = 0
      · rw [h0,p0];exact hself
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
      exact (optSmall _ _ (costNN hr) _).mp ((hbad t h0).1.trans ht)
    obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp
      (cc (h.mem_nhds (p0.symm ▸ ha)))
    exact (hbad _ (half_pos hd).ne').2 (hb (show d / 2 ∈ Metric.ball (0:ℝ) d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
      exact half_lt_self hd))
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨e,he,hb⟩ := h a ha
    have hm : Approach (fun b : W (cost r o) => b.val) a (cost r) :=
      costOfMoment hr WL.continuousAt o momentC.continuousAt
    exact (hm e he).mono fun b h' => hb b ((optSmall _ _ (costNN hr) _).mpr h')
def power (p : ℝ) := fun t : ℝ => t ^ p
theorem gaugePower {p : ℝ} (hp : 1 ≤ p) : Gauge (power p) := by
  have h : 0 < p := zero_lt_one.trans_le hp
  exact ⟨Real.zero_rpow h.ne',fun _ ht => Real.rpow_pos_of_pos ht _,
    fun _ _ ha hb => Real.rpow_le_rpow ha hb h.le,
    ⟨(2:ℝ)^p,Real.rpow_pos_of_pos zero_lt_two _,fun _ ht => (Real.mul_rpow zero_le_two ht).le⟩,
    Real.continuous_rpow_const h.le⟩
def wasserstein (p : ℝ) (a b : P E) := (opt a b (cost (power p))) ^ p⁻¹
abbrev WP (p : ℝ) (o : E) := W (cost (power p) o)
theorem wassersteinOpen {p : ℝ} (hp : 1 ≤ p) (o : E) (U : Set (WP p o)) :
    IsOpen U ↔ ∀ a ∈ U, ∃ e : ℝ, 0 < e ∧ ∀ b : WP p o,
      wasserstein p a.val b.val < e → b ∈ U := by
  have h : 0 < p := zero_lt_one.trans_le hp
  have hr := gaugePower hp
  rw [costOpen hr o]
  constructor
  · intro hu a ha
    obtain ⟨e,he,hb⟩ := hu a ha
    refine ⟨e ^ p⁻¹,Real.rpow_pos_of_pos he _,fun b ht => hb b ?_⟩
    exact (Real.rpow_lt_rpow_iff (optNonneg _ _ (costNN hr)) he.le (inv_pos.mpr h)).mp ht
  · intro hu a ha
    obtain ⟨e,he,hb⟩ := hu a ha
    refine ⟨e ^ p,Real.rpow_pos_of_pos he _,fun b ht => hb b ?_⟩
    have ht' := (Real.rpow_lt_rpow_iff (optNonneg _ _ (costNN hr))
      (Real.rpow_nonneg he.le p) (inv_pos.mpr h)).mpr ht
    rw [Real.rpow_rpow_inv he.le h.ne'] at ht'
    exact ht'
theorem simultaneous (E : Type u) [MetricSpace E] :
    ∃ t : I → P E → P E, Regular E t ∧
      ∀ p : ℝ, 1 ≤ p → ∀ o : E,
        Continuous (fun u : I × WP p o => W.mk (g:=cost (power p) o) (t u.1 u.2.val)) ∧
        (∀ s : I, 0 < s.val → ∀ a, ContinuousAt
          (fun u : I × P E => W.mk (g:=cost (power p) o) (t u.1 u.2)) (s,a)) := by
  obtain ⟨t,h⟩ := regularization (E:=E)
  exact ⟨t,h,fun _ hp o => h.moments _ (costC (gaugePower hp) o) (costNN (gaugePower hp) o)⟩

end Transport
end KW.R
end

#print axioms KW.R.Transport.avgRead
#print axioms KW.R.Transport.estimate
#print axioms KW.R.Transport.readC
#print axioms KW.R.Transport.costNN
#print axioms KW.R.Transport.costC
#print axioms KW.R.Transport.quasi
#print axioms KW.R.Transport.modulus
#print axioms KW.R.Transport.weakOfCost
#print axioms KW.R.Transport.momentOfCost
#print axioms KW.R.Transport.weights
#print axioms KW.R.Transport.atomsOne
#print axioms KW.R.Transport.complete
#print axioms KW.R.Transport.upper
#print axioms KW.R.Transport.chooseFrac
#print axioms KW.R.Transport.upperCost
#print axioms KW.R.Transport.costOfMoment
#print axioms KW.R.Transport.costAt
#print axioms KW.R.Transport.priceNN
#print axioms KW.R.Transport.independent
#print axioms KW.R.Transport.optSmall
#print axioms KW.R.Transport.optNonneg
#print axioms KW.R.Transport.costOpen
#print axioms KW.R.Transport.gaugePower
#print axioms KW.R.Transport.wassersteinOpen
#print axioms KW.R.Transport.simultaneous
