import KWComparison
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
/- Selection -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
def Selects (K : Set (P E)) (H : X → Set (Set E)) (u : X → P E) :=
  ∀ x, u x ∈ K ∧ S (u x) ∈ H x
def Allowed (H : X → Set (Set E)) :=
  ∀ x, ∀ a ∈ H x, ∀ b : Set E, b ⊆ a → b.Nonempty → b ∈ H x
def Feasible (M : Model E) (K : Set (P E)) (H : X → Set (Set E)) :=
  ∃ u : X → P E, Selects K H u ∧ Continuous (M.write ∘ u)
def MayReduce (K : Set (P E)) :=
  ∃ f : ↥K → Q E, Continuous f ∧ ∀ x, S (f x).val ⊆ S x.val
theorem byLocal {K : Set (P E)} (hd : Down K) (hl : LocalSizes K) : MayReduce K :=
  ⟨_,localLift _ hd (supportBound _ hd hl) (s:=last) one_pos,fun _ => Ssub _ _⟩
theorem transferSel {K : Set (P E)} (hd : Down K) (hr : MayReduce K)
    {H : X → Set (Set E)} (hh : Allowed H) :
    Feasible (low E) K H → Feasible (high E) K H := by
  rintro ⟨u,hu,cu⟩
  obtain ⟨f,hf,hs⟩ := hr
  let v : X → ↥K := fun x => ⟨u x,(hu x).1⟩
  have cv : Continuous v := (show Continuous u from cu).subtype_mk _
  exact ⟨fun x => (f (v x)).val,fun x =>
    ⟨hd _ (hu x).1 _ (hs _),hh _ _ (hu x).2 _ (hs _) (nonempty _)⟩,hf.comp cv⟩
theorem downSel (A B : Model E) (hc : Below A B)
    {K : Set (P E)} {H : X → Set (Set E)} : Feasible A K H → Feasible B K H := by
  rintro ⟨u,hu,cu⟩
  refine ⟨u,hu,?_⟩
  simpa only [Function.comp_def,A.rw] using Continuous.comp hc cu
theorem selectionIff {K : Set (P E)} (hd : Down K) (hr : MayReduce K)
    {H : X → Set (Set E)} (hh : Allowed H) {p : ℝ} (hp : 1 ≤ p) (o : E) :
    (Feasible (low E) K H ↔ Feasible (water hp o) K H) ∧
    (Feasible (water hp o) K H ↔ Feasible (high E) K H) := by
  have c : Below (high E) (water hp o) := QW (Transport.costC (Transport.gaugePower hp) o)
  exact ⟨⟨fun h => downSel _ _ c (transferSel hd hr hh h),downSel (water hp o) (low E) WL⟩,
    ⟨fun h => transferSel hd hr hh (downSel (water hp o) (low E) WL h),downSel _ _ c⟩⟩
theorem universalTest {K : Set (P E)} (hd : Down K) : MayReduce K ↔
    ∀ H : ↥K → Set (Set E), Allowed H → Feasible (low E) K H → Feasible (high E) K H := by
  refine ⟨fun h _ hh => transferSel hd h hh,fun h => ?_⟩
  let H := fun a : ↥K => {s : Set E | s ⊆ S a.val ∧ s.Nonempty}
  obtain ⟨u,hu,cu⟩ := h H (fun _ _ ha _ hb hn => ⟨hb.trans ha.1,hn⟩)
    ⟨Subtype.val,fun a => ⟨a.property,Set.Subset.rfl,nonempty _⟩,continuous_subtypeVal⟩
  exact ⟨fun a => ⟨u a⟩,cu,fun a => (hu a).2.1⟩
def Vals (A : Model E) (K : Set (P E)) (H : X → Set (Set E)) (J : (X → P E) → ℝ) :=
  {r | ∃ u, Selects K H u ∧ Continuous (A.write ∘ u) ∧ J u = r}
def StableTV (K : Set (P E)) (H : X → Set (Set E)) (J : (X → P E) → ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ u v, Selects K H u → Selects K H v →
    (∀ x, totalVariation (v x) (u x) ≤ d) → |J v - J u| < e
theorem valuesDown (A B : Model E) (hc : Below A B) (K : Set (P E))
    (H : X → Set (Set E)) (J : (X → P E) → ℝ) : Vals A K H J ⊆ Vals B K H J := by
  rintro _ ⟨u,hu,cu,rfl⟩
  refine ⟨u,hu,?_,rfl⟩
  simpa only [Function.comp_def,A.rw] using Continuous.comp hc cu
theorem approximateValue {K : Set (P E)} (hd : Down K) (hl : LocalSizes K)
    {H : X → Set (Set E)} (hh : Allowed H) {J : (X → P E) → ℝ} (hj : StableTV K H J)
    {r : ℝ} (hr : r ∈ Vals (low E) K H J) {e : ℝ} (he : 0 < e) :
    ∃ b ∈ Vals (high E) K H J, |b-r| < e := by
  obtain ⟨u,hu,cu,rfl⟩ := hr
  obtain ⟨d,hd',h⟩ := hj e he
  let s := small d hd'
  let v := fun x => T s (u x)
  have hv : Selects K H v := fun x =>
    ⟨hd _ (hu x).1 _ (Ssub _ _),hh _ _ (hu x).2 _ (Ssub _ _) (nonempty _)⟩
  have c : Continuous fun x => (⟨u x,(hu x).1⟩ : ↥K) := (show Continuous u from cu).subtype_mk _
  have hs : 0 < s.val := lt_min hd' one_pos
  refine ⟨_,⟨v,hv,(localLift _ hd (supportBound _ hd hl) hs).comp c,rfl⟩,h u v hu hv ?_⟩
  intro x
  have : s.val ≤ d := min_le_left _ _
  exact (tvAt s (u x)).trans (by linarith)
theorem optimum {K : Set (P E)} (hd : Down K) (hl : LocalSizes K)
    {H : X → Set (Set E)} (hh : Allowed H) {J : (X → P E) → ℝ} (hj : StableTV K H J)
    {p : ℝ} (hp : 1 ≤ p) (o : E) :
    lowerBounds (Vals (low E) K H J) = lowerBounds (Vals (water hp o) K H J) ∧
    lowerBounds (Vals (water hp o) K H J) = lowerBounds (Vals (high E) K H J) := by
  have i : Vals (high E) K H J ⊆ Vals (water hp o) K H J :=
    valuesDown (high E) (water hp o) (QW (Transport.costC (Transport.gaugePower hp) o)) _ _ _
  have j : Vals (water hp o) K H J ⊆ Vals (low E) K H J := valuesDown (water hp o) (low E) WL _ _ _
  have k : lowerBounds (Vals (high E) K H J) ⊆ lowerBounds (Vals (low E) K H J) := by
    intro r hr a ha
    by_contra! h
    obtain ⟨b,hb,he⟩ := approximateValue hd hl hh hj ha (sub_pos.mpr h)
    linarith [(abs_lt.mp he).2,show r ≤ b from hr hb]
  have lj := lowerBounds_mono_set j
  have li := lowerBounds_mono_set i
  exact ⟨Set.Subset.antisymm lj (li.trans k),Set.Subset.antisymm li (k.trans lj)⟩

end KW.R
end

/- Obstruction -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
def FullFace (E : Type u) [MetricSpace E] :=
  ∀ (s : Finset E), s.Nonempty → ∀ g : Face s → P E, Continuous g →
    (∀ y, S (g y) ⊆ S y.val) → ∃ y, (s : Set E) ⊆ S (g y)
theorem nearPure {x : E} {e : ℝ} (he : 0 < e) {a : P E} (h : S a ⊆ Metric.ball x e) :
    dist a (pureP x) ≤ e := by
  rw [dist_comm]
  apply close' he
  intro A B hb
  have hn : 0 ≤ mass a.val B := posE a fun _ _ => by split <;> simp
  change (if x ∈ A then (1:ℝ) else 0) ≤ mass a.val B + e
  split
  · rename_i hx
    have h1 : mass a.val B = 1 := by
      unfold mass
      refine Eq.trans ?_ (cst a 1)
      apply cong
      intro y hy
      have hxy : dist x y < e := by rw [dist_comm];exact h hy
      exact if_pos (hb x hx y hxy)
    linarith
  linarith
theorem localNecessary (top : FullFace E) {K : Set (P E)} (hd : Down K)
    (hp : ∀ x, pureP x ∈ K) (hr : MayReduce K) : LocalSizes K := by
  obtain ⟨f,hf,hs⟩ := hr
  intro x
  by_contra! bad
  have fail (j : ℕ) : ∃ b ∈ K, S b ⊆ Metric.ball x (rad j) ∧ ¬ cap j b.val := by
    exact bad _ Metric.isOpen_ball (Metric.mem_ball_self (rad_pos j)) j
  have pick (j : ℕ) : ∃ a : ↥K, dist a.val (pureP x) ≤ rad j ∧ ¬ cap j (f a).val.val := by
    obtain ⟨b,hb,hx,hc⟩ := fail j
    let s := (fin b).toFinset
    have eq : (s : Set E) = S b := (fin b).coe_toFinset
    have ne : s.Nonempty := by
      obtain ⟨z,hz⟩ := nonempty b
      exact ⟨z,(fin b).mem_toFinset.mpr hz⟩
    let u : Face s → ↥K := fun a => ⟨a.val,hd b hb a.val (eq ▸ a.property)⟩
    have cu : Continuous u := continuous_subtypeVal.subtype_mk _
    obtain ⟨y,hy⟩ := top s ne _ (QL.comp (hf.comp cu)) (fun t => hs (u t))
    refine ⟨u y,nearPure (rad_pos _) (y.property.trans (eq.symm ▸ hx)),fun hc' => hc ?_⟩
    exact retainCap hc' (by rw [←eq];exact hy)
  choose a ha hb using pick
  let z : ↥K := ⟨pureP x,hp x⟩
  have ht : Tendsto a atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [rad_small he] with j hj
    exact lt_of_le_of_lt (ha j) hj
  obtain ⟨n,hn⟩ := compactBound (((hf.tendsto z).comp ht).isCompact_insert_range)
  exact hb n (hn _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)))

end KW.R
end

/- SimplexStep -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
abbrev Simplex (n : ℕ) := {w : Fin n → ℝ // valid w}
def SimplexFP := ∀ n : ℕ, 0 < n → ∀ F : Simplex n → Simplex n,
    Continuous F → ∃ x, F x = x
theorem fullFaceOfFP (fixed : SimplexFP) : FullFace E := by
  intro s hs g hg hg'
  let n := Fintype.card (↥s)
  let x : Fin n → E := enumerate s
  have hn : 0 < n := by simpa [n] using Finset.card_pos.mpr hs
  have xi : Function.Injective x := fun _ _ e =>
    (Fintype.equivFin (↥s)).symm.injective (Subtype.ext e)
  have xr : Set.range x = (s : Set E) := enumRange _
  let r := fun b : Simplex n => (⟨(x,b.val),b.property⟩ : Row E n)
  have cr : Continuous r := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have hs' (b : Simplex n) : S (row (r b)) ⊆ (s : Set E) := by
    intro y hy
    obtain ⟨i,hi,_⟩ := atom_index (r b) hy
    rw [← xr];exact ⟨i,hi⟩
  let P0 := fun b => (⟨row (r b),hs' b⟩ : Face s)
  have c0 : Continuous P0 := (rowC.comp cr).subtype_mk _
  let t := fun b => g (P0 b)
  have ts (b) : S (t b) ⊆ (s : Set E) := (hg' _).trans (hs' b)
  have tc : Continuous fun b => (⟨t b,ts b⟩ : Face s) := (hg.comp c0).subtype_mk _
  let d := (n:ℝ)⁻¹
  have dn : 0 < d := inv_pos.mpr (Nat.cast_pos.mpr hn)
  let w := fun b i => max (d - atom (t b).val (x i)) 0
  have cw (i) : Continuous fun b => w b i :=
    (continuous_const.sub ((coordC s (x i)).comp tc)).max continuous_const
  have wn (b i) : 0 ≤ w b i := le_max_right _ _
  let z := fun b => ∑ i, w b i
  have cz : Continuous z := continuous_finsetSum _ fun i _ => cw i
  by_contra! omitted
  have posMissing (b) (i) (hi : x i ∉ S (t b)) : 0 < w b i := by
    have h : atom (t b).val (x i) ≤ 0 := le_of_not_gt hi
    exact lt_of_lt_of_le (sub_pos.mpr (h.trans_lt dn)) (le_max_left _ _)
  have zp (b) : 0 < z b := by
    have h : ¬ (s : Set E) ⊆ S (t b) := omitted (P0 b)
    obtain ⟨y,hy,hm⟩ := Set.not_subset.mp h
    rw [←xr] at hy
    obtain ⟨i,rfl⟩ := hy
    exact sum_pos' (fun j _ => wn _ j) ⟨i,mem_univ _,posMissing _ i hm⟩
  let F : Simplex n → Simplex n := fun b => ⟨fun i => w b i / z b,
    fun i => div_nonneg (wn _ _) (zp _).le,by
      simp only [div_eq_mul_inv,←sum_mul];exact mul_inv_cancel₀ (zp b).ne'⟩
  have cf : Continuous F := (continuous_pi fun i => (cw i).div cz
    (fun b => (zp b).ne')).subtype_mk _
  obtain ⟨b,hb⟩ := fixed _ hn F cf
  have bp (i) : 0 < b.val i := by
    by_cases h : x i ∈ S (t b)
    · obtain ⟨j,hj,hw⟩ := atom_index (r b) (hg' _ h)
      rw [← xi hj]
      exact hw
    have e := congrArg (fun v : Simplex n => v.val i) hb
    exact (div_pos (posMissing _ _ h) (zp _)).trans_eq e
  have smallAtom (i) : atom (t b).val (x i) < d := by
    by_contra! h
    have eq : w b i = 0 := max_eq_right (sub_nonpos.mpr h)
    have e : w b i / z b = b.val i := congrArg (fun v : Simplex n => v.val i) hb
    rw [eq,zero_div] at e
    exact (bp i).ne e
  have hsum : ∑ y ∈ s, atom (t b).val y < ∑ _y ∈ s, d := by
    apply sum_lt_sum_of_nonempty hs
    intro y hy
    obtain ⟨i,hi⟩ := (show y ∈ Set.range x from by rw [xr];exact hy)
    rw [←hi];exact smallAtom i
  have h1 : ∑ y ∈ s, atom (t b).val y = 1 := by
    simpa using (exp_sum (t b) (fun _ => 1) s (ts b)).symm
  have h2 : ∑ _y ∈ s, d = 1 := by
    rw [sum_const,nsmul_eq_mul,show s.card = n by simp [n]]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'
  rw [h1,h2] at hsum
  exact (lt_irrefl _) hsum
theorem localIffOfFP (fixed : SimplexFP) {K : Set (P E)} (hd : Down K)
    (hp : ∀ x, pureP x ∈ K) :
    (LocalSizes K ↔ MayReduce K) ∧ (MayReduce K ↔
      ∀ H : ↥K → Set (Set E), Allowed H → Feasible (low E) K H → Feasible (high E) K H) :=
  ⟨⟨byLocal hd,localNecessary (fullFaceOfFP fixed) hd hp⟩,universalTest hd⟩

end KW.R
end

/- Instances -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] {U : X → Set E}
theorem sandwich {p : ℝ} (hp : 1 ≤ p) (o : E) :
    Below (high E) (water hp o) ∧ Below (water hp o) (low E) :=
  ⟨QW (Transport.costC (Transport.gaugePower hp) o),WL⟩
theorem concreteFibers [TopologicalSpace Y] {f : E → Y} (hf : Continuous f) (n : ℕ) :
    let A := high E
    let B := low E
    let K := over f n
    let h := overDown f n
    Continuous (base A f n) ∧ Continuous (base B f n) ∧
    Continuous (mapRes A B K) ∧ Continuous (retractRes A B h) ∧
    Continuous (motion A h) ∧ Continuous (motion B h) ∧
    (∀ a, motion A h (a,ini) = a ∧
      motion A h (a,last) = retractRes A B h (mapRes A B K a) ∧
      base B f n (mapRes A B K a) = base A f n a ∧
      ∀ t, base A f n (motion A h (a,t)) = base A f n a) ∧
    (∀ b, motion B h (b,ini) = b ∧
      motion B h (b,last) = mapRes A B K (retractRes A B h b) ∧
      base A f n (retractRes A B h b) = base B f n b ∧
      ∀ t, base B f n (motion B h (b,t)) = base B f n b) :=
  ⟨baseC _ hf n,baseC _ hf n,fiberInverse (high E) (low E) f n goodQ.1 goodL.1 continuous_id QL⟩

end KW.R
end

