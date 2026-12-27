import KWC05Base
import KWBrouwer

/- C05, in the support-family formulation of CLAIMS.md. -/
/- Families -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {Z : Type v} {X : Type w}


/-- The input simplex in the upstream theorem is definitionally the same subtype. -/
theorem simplexFixed : SimplexFP := by
  intro n hn F hF
  exact Brouwer (n:=⟨n,hn⟩) F hF
theorem fullFace [MetricSpace E] : FullFace E := fullFaceOfFP simplexFixed
theorem necessity [MetricSpace E] {K : Set (P E)} (hd : Down K)
    (hp : ∀ x, pureP x ∈ K) (hr : MayReduce K) : LocalSizes K :=
  localNecessary fullFace hd hp hr

namespace Hereditary
structure Family (K : Set (Set E)) : Prop where
  single : ∀ x, {x} ∈ K
  finite : ∀ s ∈ K, s.Finite
  inhabited : ∀ s ∈ K, s.Nonempty
  down : ∀ s ∈ K, ∀ r : Set E, r ⊆ s → r.Nonempty → r ∈ K
def laws (K : Set (Set E)) : Set (P E) := {a | S a ∈ K}
variable {K : Set (Set E)}
theorem closedUnder (h : Family K) : Down (laws K) :=
  fun a ha b hs => h.down _ ha _ hs (nonempty b)
variable [MetricSpace E]
theorem verticesIn (h : Family K) (x : E) : pureP x ∈ laws K := by
  change S (pureP x) ∈ K
  rw [pureS]; exact h.single x
theorem size (a : P E) (n : ℕ) : cap n a.val ↔ (S a).ncard ≤ n := by
  rw [capCard,← Set.ncard_coe_finset,(fin a).coe_toFinset]
theorem supported (h : Family K) {s : Set E} (hs : s ∈ K) : ∃ a ∈ laws K, S a = s := by
  let t := (h.finite _ hs).toFinset
  have e : (t : Set E) = s := (h.finite _ hs).coe_toFinset
  have hn : t.Nonempty := by
    obtain ⟨x,hx⟩ := h.inhabited _ hs
    exact ⟨x,(h.finite _ hs).mem_toFinset.mpr hx⟩
  obtain ⟨a,ha⟩ := realize _ hn
  exact ⟨a,show S a ∈ K from (ha.trans e).symm ▸ hs,ha.trans e⟩
def LocalBound (K : Set (Set E)) :=
  ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ n : ℕ, ∀ s ∈ K, s ⊆ U → s.ncard ≤ n
theorem localBridge (h : Family K) : LocalBound K ↔ LocalSizes (laws K) := by
  constructor
  · intro hl x
    obtain ⟨U,o,hx,n,hn⟩ := hl x
    exact ⟨U,o,hx,n,fun a ha hs => (size _ _).mpr (hn _ ha hs)⟩
  intro hl x
  obtain ⟨U,o,hx,n,hn⟩ := hl x
  refine ⟨U,o,hx,n,?_⟩
  intro s hs hu
  obtain ⟨a,ha,rfl⟩ := supported h hs
  exact (size _ _).mp (hn _ ha hu)
abbrev DomainK (M : Model E) (K : Set (Set E)) := Res M (laws K)
def HasReduction (K : Set (Set E)) :=
  ∃ F : DomainK (low E) K → DomainK (high E) K, Continuous F ∧
    ∀ a, S (F a).val.val ⊆ S a.val
theorem reductionBridge (h : Family K) : HasReduction K ↔ MayReduce (laws K) := by
  constructor
  · rintro ⟨F,c,s⟩
    exact ⟨_,continuous_subtypeVal.comp c,s⟩
  rintro ⟨F,c,s⟩
  exact ⟨fun a => ⟨F a,closedUnder h _ a.property _ (s a)⟩,c.subtype_mk _,s⟩
theorem iffReduction (h : Family K) : LocalBound K ↔ HasReduction K :=
  (localBridge h).trans (((localIffOfFP simplexFixed (closedUnder h)
    (verticesIn h)).1).trans (reductionBridge h).symm)
end Hereditary

end KW.R
end

/- Quantifiers -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {Z : Type v} {X : Type w}


namespace Hereditary
variable [MetricSpace E] {K : Set (Set E)}
def Assignment (K : Set (Set E)) (H : Z → Set (Set E)) :=
  (∀ z, H z ⊆ K) ∧ Allowed H
def ChoiceExists [TopologicalSpace Z] (M : Model E) (K : Set (Set E))
    (H : Z → Set (Set E)) :=
  ∃ f : Z → DomainK M K, Continuous f ∧ ∀ z, S (M.read (f z).val) ∈ H z
theorem choices [TopologicalSpace Z] (M : Model E) (H : Z → Set (Set E)) :
    ChoiceExists M K H ↔ Feasible M (laws K) H := by
  constructor
  · rintro ⟨f,c,h⟩
    refine ⟨fun z => M.read (f z).val,fun z => ⟨(f z).property,h z⟩,?_⟩
    simp only [Function.comp_def,M.wr]
    exact continuous_subtypeVal.comp c
  rintro ⟨f,h,c⟩
  have mem (z) : M.read (M.write (f z)) ∈ laws K := by rw [M.rw];exact (h z).1
  refine ⟨fun z => ⟨_,mem z⟩,c.subtype_mk _,fun z => ?_⟩
  change S (M.read (M.write (f z))) ∈ H z
  rw [M.rw];exact (h z).2
def Agree [TopologicalSpace Z] (K : Set (Set E)) (H : Z → Set (Set E))
    {p : ℝ} (hp : 1 ≤ p) (o : E) :=
  (ChoiceExists (low E) K H ↔ ChoiceExists (water hp o) K H) ∧
  (ChoiceExists (water hp o) K H ↔ ChoiceExists (high E) K H)
theorem anyParameter [TopologicalSpace Z] (h : Family K) (hr : HasReduction K)
    (H : Z → Set (Set E)) (ha : Assignment K H) {p : ℝ} (hp : 1 ≤ p) (o : E) :
    Agree K H hp o := by
  simp only [Agree,choices]
  exact selectionIff (closedUnder h) ((reductionBridge h).mp hr) ha.2 hp o
/-- Universal comparison at every parameter-space universe at least as large as E. -/
def Universal (K : Set (Set E)) {p : ℝ} (hp : 1 ≤ p) (o : E) :=
  ∀ (Z : Type (max u v)) [TopologicalSpace Z] (H : Z → Set (Set E)),
    Assignment K H → Agree K H hp o
theorem iffUniversal (h : Family K) {p : ℝ} (hp : 1 ≤ p) (o : E) :
    HasReduction K ↔ Universal.{u,v} K hp o := by
  constructor
  · intro r Z _ H ha
    exact anyParameter h r H ha hp o
  intro ht
  let Y := ULift.{v} (DomainK (low E) K)
  let H := fun z : Y => {s : Set E | s ⊆ S z.down.val ∧ s.Nonempty}
  have Hmem : Assignment K H := by
    refine ⟨fun z s hs => h.down _ z.down.property s hs.1 hs.2,
      fun _ _ hu _ hv hn => ⟨hv.trans hu.1,hn⟩⟩
  have lowOk : ChoiceExists (low E) K H :=
    ⟨ULift.down,continuous_uliftDown,fun z => ⟨Set.Subset.rfl,nonempty _⟩⟩
  have eq := ht Y H Hmem
  obtain ⟨f,c,hf⟩ := eq.2.mp (eq.1.mp lowOk)
  exact ⟨_,c.comp continuous_uliftUp,fun a => (hf (ULift.up a)).1⟩
theorem threeConditions (h : Family K) {p : ℝ} (hp : 1 ≤ p) (o : E) :
    (LocalBound K ↔ HasReduction K) ∧
    (HasReduction K ↔ Universal.{u,v} K hp o) ∧
    (Universal.{u,v} K hp o ↔ LocalBound K) :=
  ⟨iffReduction h,iffUniversal h hp o,((iffUniversal h hp o).symm.trans (iffReduction h).symm)⟩
end Hereditary

end KW.R
end

/- Values -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {Z : Type v} {X : Type w}


namespace Hereditary
variable [MetricSpace E] {K : Set (Set E)} {H : Z → Set (Set E)}
/-- The domain of the objective imposes support constraints only. -/
abbrev Candidate (K : Set (Set E)) (H : Z → Set (Set E)) :=
  {f : Z → P E // Selects (laws K) H f}
def supTV (u v : Candidate K H) :=
  sSup (insert 0 (Set.range fun x => totalVariation (u.val x) (v.val x)))
def UniformTV (J : Candidate K H → ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ u v, supTV u v < d → |J u - J v| < e
theorem tvBounds (a b : P E) : 0 ≤ totalVariation a b ∧ totalVariation a b ≤ 1 := by
  have h (A : Set E) : |mass a.val A - mass b.val A| ≤ 1 := by
    have m (u : P E) : 0 ≤ mass u.val A ∧ mass u.val A ≤ 1 :=
      ⟨posE u (fun _ _ => by split <;> simp),bound u (fun _ _ => by split <;> simp)⟩
    exact abs_le.mpr ⟨by linarith [(m a).1,(m b).2],by linarith [(m b).1,(m a).2]⟩
  let D := Set.range (fun A : Set E => |mass a.val A - mass b.val A|)
  have hu : ∀ d ∈ D, d ≤ 1 := by rintro _ ⟨A,rfl⟩;exact h A
  exact ⟨(abs_nonneg _).trans (le_csSup (s:=D) ⟨1,hu⟩ (Set.mem_range_self (∅ : Set E))),
    csSup_le (Set.range_nonempty _) hu⟩
theorem supTV_le {u v : Candidate K H} {d : ℝ} (hd : 0 ≤ d) :
    supTV u v ≤ d ↔ ∀ x, totalVariation (u.val x) (v.val x) ≤ d := by
  constructor
  · intro h x
    have hu : BddAbove (insert 0 (Set.range fun z => totalVariation (u.val z) (v.val z))) := by
      refine ⟨1,?_⟩
      rintro _ (rfl|⟨z,rfl⟩)
      · exact zero_le_one
      exact (tvBounds _ _).2
    exact (le_csSup hu (Set.mem_insert_of_mem _ (Set.mem_range_self x))).trans h
  intro h
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨x,rfl⟩)
  · exact hd
  exact h x
def extendJ (J : Candidate K H → ℝ) (u : Z → P E) :=
  if h : Selects (laws K) H u then J ⟨u,h⟩ else 0
theorem stableOfUniform {J : Candidate K H → ℝ} (h : UniformTV J) :
    StableTV (laws K) H (extendJ J) := by
  intro e he
  obtain ⟨d,hd,hh⟩ := h e he
  refine ⟨d/2,half_pos hd,fun u v hu hv hs => ?_⟩
  unfold extendJ
  rw [dite_eq_left hv,dite_eq_left hu]
  apply hh ⟨v,hv⟩ ⟨u,hu⟩
  exact lt_of_le_of_lt ((supTV_le (u:=⟨v,hv⟩) (v:=⟨u,hu⟩) (K:=K) (H:=H)
    (half_pos hd).le).mpr hs) (half_lt_self hd)
theorem inf_transfer {A B : Set ℝ} (h : lowerBounds B ⊆ lowerBounds A) :
    sInf ((fun x : ℝ => (x : EReal)) '' B) ≤ sInf ((fun x : ℝ => (x : EReal)) '' A) := by
  apply le_sInf
  rintro _ ⟨a,ha,rfl⟩
  by_contra! bad
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real bad
  have b : r ∈ lowerBounds B := fun x hx =>
    EReal.coe_le_coe_iff.mp (hr'.le.trans (sInf_le ⟨x,hx,rfl⟩))
  exact (not_le.mpr (EReal.coe_lt_coe_iff.mp hr)) (h b ha)
theorem inf_equal {A B : Set ℝ} (h : lowerBounds A = lowerBounds B) :
    sInf ((fun x : ℝ => (x : EReal)) '' A) = sInf ((fun x : ℝ => (x : EReal)) '' B) :=
  le_antisymm (inf_transfer h.subset) (inf_transfer h.symm.subset)
variable [TopologicalSpace Z]
def objective (M : Model E) (J : Candidate K H → ℝ) : EReal :=
  sInf {r : EReal | ∃ u : Candidate K H, Continuous (M.write ∘ u.val) ∧ r = ↑(J u)}
theorem costBridge (M : Model E) (J : Candidate K H → ℝ) :
    objective M J = sInf ((fun x : ℝ => (x : EReal)) '' Vals M (laws K) H (extendJ J)) := by
  apply congrArg sInf
  ext x
  constructor
  · rintro ⟨u,c,rfl⟩
    exact ⟨J u,⟨u.val,u.property,c,by simp [extendJ,u.property]⟩,rfl⟩
  rintro ⟨_,⟨u,h,c,rfl⟩,rfl⟩
  exact ⟨⟨u,h⟩,c,by simp [extendJ,h]⟩
theorem emptyCost (M : Model E) (J : Candidate K H → ℝ) (h : ¬ChoiceExists M K H) :
    objective M J = ⊤ := by
  rw [costBridge]
  have v : Vals M (laws K) H (extendJ J) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨u,hu,c,_⟩
    exact h ((choices _ _).mpr ⟨u,hu,c⟩)
  simp [v]
theorem sameInfimum (h : Family K) (hl : LocalBound K) (hh : Assignment K H)
    {J : Candidate K H → ℝ} (hj : UniformTV J) {p : ℝ} (hp : 1 ≤ p) (o : E) :
    objective (low E) J = objective (water hp o) J ∧
    objective (water hp o) J = objective (high E) J := by
  obtain ⟨i,j⟩ := optimum (closedUnder h) ((localBridge h).mp hl)
    hh.2 (stableOfUniform hj) hp o
  simp only [costBridge]
  exact ⟨inf_equal i,inf_equal j⟩
end Hereditary

end KW.R
end

/- Equivalences -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {Z : Type v} {X : Type w}


namespace Hereditary
variable [MetricSpace E] {K : Set (Set E)}
def PreservesSupport (M : Model E) (K : Set (Set E)) (F : C(DomainK M K,DomainK M K)) :=
  ∀ a, S (M.read (F a).val) ⊆ S (M.read a.val)
def Witnesses (A B : Model E) (K : Set (Set E)) :=
  ∃ (F : C(DomainK A K,DomainK B K)) (G : C(DomainK B K,DomainK A K)),
    (∀ a, B.read (F a).val = A.read a.val) ∧
    (∀ b, S (A.read (G b).val) ⊆ S (B.read b.val)) ∧
    Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id _) (G.comp F) (PreservesSupport A K)) ∧
    Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id _) (F.comp G) (PreservesSupport B K))
theorem witnessesOf (h : Family K) (hl : LocalBound K) (A B : Model E)
    (ha : Follows A) (hb : Follows B) (hq : Below (high E) A) (hc : Below A B) :
    Witnesses A B K := by
  let hd := closedUnder h
  obtain ⟨c,d,e,f,u,v⟩ := restrictEquiv A B hd
    (supportBound _ hd ((localBridge h).mp hl)) ha hb hq hc
  refine ⟨⟨_,c⟩,⟨_,d⟩,readMap A B _,readBack A B hd,?_,?_⟩
  · exact ⟨{ toFun := fun z => motion A hd (z.2,z.1)
             continuous_toFun := e.comp continuous_swap
             map_zero_left := fun a => (u a).1
             map_one_left := fun a => (u a).2
             prop' := fun t a => motionS A hd a t }⟩
  exact ⟨{ toFun := fun z => motion B hd (z.2,z.1)
           continuous_toFun := f.comp continuous_swap
           map_zero_left := fun b => (v b).1
           map_one_left := fun b => (v b).2
           prop' := fun t b => motionS B hd b t }⟩
theorem allIdentities (h : Family K) (hl : LocalBound K) {p : ℝ} (hp : 1 ≤ p) (o : E) :
    Witnesses (high E) (low E) K ∧ Witnesses (high E) (water hp o) K ∧
    Witnesses (water hp o) (low E) K := by
  have w := (goodW _ (Transport.costC (Transport.gaugePower hp) o)
      (Transport.costNN (Transport.gaugePower hp) o)).1
  obtain ⟨q,l⟩ := sandwich hp o
  exact ⟨witnessesOf h hl _ _ goodQ.1 goodL.1 continuous_id QL,
    witnessesOf h hl _ _ goodQ.1 w continuous_id q,witnessesOf h hl _ _ w goodL.1 q l⟩
end Hereditary

end KW.R
end

/- Conclusion -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {Z : Type v} {X : Type w}


namespace Hereditary
variable [MetricSpace E] {K : Set (Set E)}
/-- All clauses of C05, for each exponent and choice of origin. The size of
the parameter space in the forward direction is independent of that of E. -/
theorem C05 (h : Family K) {p : ℝ} (hp : 1 ≤ p) (o : E) :
    (LocalBound K ↔ HasReduction K) ∧
    (HasReduction K ↔ Universal.{u,v} K hp o) ∧
    (LocalBound K → Witnesses (high E) (low E) K ∧
      Witnesses (high E) (water hp o) K ∧ Witnesses (water hp o) (low E) K) ∧
    (LocalBound K → ∀ (Z : Type v) [TopologicalSpace Z] (H : Z → Set (Set E)),
      Assignment K H → Agree K H hp o ∧
        ∀ J : Candidate K H → ℝ, UniformTV J →
        objective (low E) J = objective (water hp o) J ∧
        objective (water hp o) J = objective (high E) J) := by
  refine ⟨iffReduction h,iffUniversal h hp o,fun hl => allIdentities h hl hp o,?_⟩
  intro hl Z _ H hh
  exact ⟨anyParameter h ((iffReduction h).mp hl) H hh hp o,
    fun _ hj => sameInfimum h hl hh hj hp o⟩

def allFaces (E : Type u) := {s : Set E | s.Finite ∧ s.Nonempty}
theorem allFamily : Family (allFaces E) :=
  ⟨fun x => ⟨Set.finite_singleton x,Set.singleton_nonempty x⟩,fun _ h => h.1,
    fun _ h => h.2,fun _ h _ hu hn => ⟨h.1.subset hu,hn⟩⟩
theorem unrestrictedCriterion : HasReduction (allFaces E) ↔ DiscreteTopology E := by
  rw [←iffReduction allFamily,discreteTopology_iff_isOpen_singleton]
  constructor
  · intro h x
    obtain ⟨U,ho,hx,n,hn⟩ := h x
    have hf : U.Finite := by
      by_contra hu
      obtain ⟨s,hs,finS,eq⟩ := Set.Infinite.exists_subset_ncard_eq hu (n+1)
      have he := hn _ ⟨finS,(Set.ncard_pos finS).mp (eq.symm ▸ Nat.succ_pos n)⟩ hs
      omega
    have eq : {x} = U \ (U \ {x}) := by ext y;by_cases e : y = x <;> simp [e,hx]
    rw [eq]
    exact ho.sdiff (show (U \ {x}).Finite from hf.sdiff).isClosed
  intro ho x
  exact ⟨{x},ho x,Set.mem_singleton _,1,fun _ _ h =>
    (Set.ncard_le_ncard h (Set.finite_singleton x)).trans_eq (Set.ncard_singleton _)⟩
theorem noUniformRemoval (h : ¬DiscreteTopology E) :
    ¬ ∃ F : P E → Q E, Continuous F ∧ ∀ a, S (F a).val ⊆ S a := by
  rintro ⟨F,hf,hs⟩
  exact h (unrestrictedCriterion.mp ((reductionBridge allFamily).mpr
    ⟨_,hf.comp continuous_subtypeVal,fun a => hs a.val⟩))
end Hereditary

end KW.R
end

#print axioms KW.R.Hereditary.C05
#print axioms KW.R.Hereditary.unrestrictedCriterion
#print axioms KW.R.Hereditary.noUniformRemoval
