import KWC05
noncomputable section
open scoped Classical
namespace KW.R.PathContract
universe u v
example (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    (∀ x : X, acat x = dcat x) ∧ (∀ r : ℕ, ∀ hr : 2 ≤ r, ATC X hr = dTC X hr) :=
  KW.metrizable_version X

variable {E : Type u} [MetricSpace E] {B : Type v} [TopologicalSpace B]
def hasSection (A : Model E) (f : E → B) (n : ℕ) :=
  ∃ s : B → Res A (over f n), Continuous s ∧ ∀ b, base A f n (s b) = b
def price (A : Model E) (f : E → B) := least fun k => hasSection A f (k+1)
example {p : ℝ} (hp : 1 ≤ p) (o : E) (f : E → B) :
    (∀ n, (hasSection (high E) f n ↔ hasSection (water hp o) f n) ∧
      (hasSection (water hp o) f n ↔ hasSection (low E) f n)) ∧
    price (high E) f = price (water hp o) f ∧ price (water hp o) f = price (low E) f :=
  KW.R.allFibres hp o f
end KW.R.PathContract
end
