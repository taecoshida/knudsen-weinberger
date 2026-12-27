import KWC05
/- A separate statement check. Restate all clauses without using the project
   abbreviations for the C05 predicates in the target. Shared base models
   are checked against the mathematical definitions in the audit. -/
noncomputable section
open scoped Classical
namespace KW.R.Check
universe u v
variable {E : Type u} [MetricSpace E] (K : Set (Set E))

abbrev Space (M : Model E) := {a : M.obj // S (M.read a) ∈ K}
def LocallyFiniteSize :=
  ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ n : ℕ, ∀ s ∈ K, s ⊆ U → s.ncard ≤ n
def Reduces :=
  ∃ f : {a : P E // S a ∈ K} → {a : Q E // S a.val ∈ K},
    Continuous f ∧ ∀ a, S (f a).val.val ⊆ S a.val
def Constraints {Z : Type*} (A : Z → Set (Set E)) :=
  (∀ z, A z ⊆ K) ∧ (∀ z, ∀ a ∈ A z, ∀ b : Set E, b ⊆ a → b.Nonempty → b ∈ A z)
def ExistsSelection {Z : Type*} [TopologicalSpace Z] (A : Z → Set (Set E)) (M : Model E) :=
  ∃ f : Z → Space K M, Continuous f ∧ ∀ z, S (M.read (f z).val) ∈ A z
def Equivalent {Z : Type*} [TopologicalSpace Z] (A : Z → Set (Set E))
    {p : ℝ} (hp : 1 ≤ p) (o : E) :=
  (ExistsSelection K A (low E) ↔ ExistsSelection K A (water hp o)) ∧
  (ExistsSelection K A (water hp o) ↔ ExistsSelection K A (high E))

def Deformation (A B : Model E) :=
  ∃ (i : C(Space K A, Space K B)) (r : C(Space K B, Space K A)),
    (∀ x, B.read (i x).val = A.read x.val) ∧
    (∀ y, S (A.read (r y).val) ⊆ S (B.read y.val)) ∧
    Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id _) (r.comp i)
      (fun f => ∀ x, S (A.read (f x).val) ⊆ S (A.read x.val))) ∧
    Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id _) (i.comp r)
      (fun f => ∀ y, S (B.read (f y).val) ⊆ S (B.read y.val)))

abbrev Maps {Z : Type*} (A : Z → Set (Set E)) :=
  {f : Z → P E // ∀ z, S (f z) ∈ K ∧ S (f z) ∈ A z}
def Modulus {Z : Type*} (A : Z → Set (Set E)) (J : Maps K A → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Maps K A,
    sSup (insert (0 : ℝ) (Set.range (fun z => sSup (Set.range
      (fun F : Set E => |mass (u.val z).val F - mass (v.val z).val F|))))) < δ →
      |J u - J v| < ε
def Value {Z : Type*} [TopologicalSpace Z] (A : Z → Set (Set E))
    (J : Maps K A → ℝ) (M : Model E) : EReal :=
  sInf {x : EReal | ∃ u : Maps K A, Continuous (M.write ∘ u.val) ∧ x = ↑(J u)}

-- No argument for a fixed point theorem, compactness, countability, a global
-- support bound, or prior existence of a feasible solution is available here.
example (h₁ : ∀ x : E, {x} ∈ K) (h₂ : ∀ s ∈ K, s.Finite)
    (h₃ : ∀ s ∈ K, s.Nonempty)
    (h₄ : ∀ s ∈ K, ∀ r : Set E, r ⊆ s → r.Nonempty → r ∈ K)
    {p : ℝ} (hp : 1 ≤ p) (o : E) :
    (LocallyFiniteSize K ↔ Reduces K) ∧
    (Reduces K ↔ ∀ (Z : Type (max u v)) [TopologicalSpace Z] (A : Z → Set (Set E)),
      Constraints K A → Equivalent K A hp o) ∧
    (LocallyFiniteSize K → Deformation K (high E) (low E) ∧
      Deformation K (high E) (water hp o) ∧ Deformation K (water hp o) (low E)) ∧
    (LocallyFiniteSize K → ∀ (Z : Type v) [TopologicalSpace Z] (A : Z → Set (Set E)),
      Constraints K A → Equivalent K A hp o ∧
        ∀ J : Maps K A → ℝ, Modulus K A J →
          Value K A J (low E) = Value K A J (water hp o) ∧
          Value K A J (water hp o) = Value K A J (high E)) :=
  Hereditary.C05.{u,v} (K:=K) ⟨h₁,h₂,h₃,h₄⟩ hp o

-- Probe which assumptions and types the compiler actually saw.
set_option pp.fullNames true in
#check @KW.R.Hereditary.C05
#print axioms KW.R.Hereditary.C05
end KW.R.Check
end
