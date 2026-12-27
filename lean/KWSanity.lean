import KWComplete

/-! Semantic tests: the cost admits zero, forbids empty fibers, and the
    comparison does not identify disjoint constraints or all inputs. -/
noncomputable section
open scoped Classical
namespace KW.Sanity
universe u v
variable {E : Type u} {B : Type v} [TopologicalSpace B]

theorem zero_atoms_impossible (μ : Law E) : ¬cap 0 μ := by
  rintro ⟨r,_⟩
  exact Nat.lt_irrefl 0 (count_pos r)
theorem constant_candidate (T : TopologicalSpace (Law E)) (x : E)
    (A : B → Set E) (h : ∀ b, x ∈ A b) : solves T 1 A := by
  let r : Row E 1 := ⟨(fun _ => x,fun _ => 1), by
    constructor
    · intro i
      exact zero_le_one
    · simp⟩
  let _ : TopologicalSpace (Law E) := T
  refine ⟨fun _ => law r,continuous_const,fun b => ⟨⟨r,rfl⟩,?_⟩⟩
  intro y hy
  obtain ⟨i,hi,_⟩ := atom_index r hy
  rw [←hi]
  exact h b

theorem zero_cost (T : TopologicalSpace (Law E)) (x : E)
    (A : B → Set E) (h : ∀ b, x ∈ A b) : cost T A = some 0 := by
  have h0 := constant_candidate T x A h
  have hex : ∃ k, solves T (k+1) A := ⟨0,h0⟩
  unfold cost least
  rw [dite_eq_left hex]
  exact congrArg some (Nat.eq_zero_of_le_zero (Nat.find_min' hex h0))

theorem empty_fiber (T : TopologicalSpace (Law E)) (p : E → B)
    (b : B) (h : ∀ x, p x ≠ b) : secat T p = none := by
  unfold secat cost least
  apply dite_eq_right
  rintro ⟨k,f,_,hf⟩
  obtain ⟨x,hx⟩ := has_atom _ _ (hf b).1
  exact h x ((hf b).2 x hx)

theorem singleton_category : acat (X:=Unit) () = some 0 ∧ dcat (X:=Unit) () = some 0 := by
  have h : dcat (X:=Unit) () = some 0 :=
    zero_cost _ (ContinuousMap.const I ()) _ fun _ =>
      ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  exact ⟨(category ()).trans h,h⟩
theorem singleton_sequential (r : ℕ) (hr : 2 ≤ r) :
    ATC Unit hr = some 0 ∧ dTC Unit hr = some 0 := by
  have h : dTC Unit hr = some 0 :=
    zero_cost _ (ContinuousMap.const I ()) _ fun _ => Subsingleton.elim _ _
  exact ⟨(sequential _ hr).trans h,h⟩

theorem missed_endpoint : secat (metric ℝ).quotientTop (fun _ : ℝ => (0 : ℝ)) = none ∧
    secat (metric ℝ).lpTop (fun _ : ℝ => (0 : ℝ)) = none :=
  ⟨empty_fiber _ _ 1 (fun _ => zero_ne_one),empty_fiber _ _ 1 (fun _ => zero_ne_one)⟩
end KW.Sanity
