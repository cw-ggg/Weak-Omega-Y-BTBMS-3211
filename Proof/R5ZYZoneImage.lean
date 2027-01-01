import R5ZYZoneMonotone
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem strict_of_admissible (p : Admissible bs) : Strict bs :=
  (strict_iff (fun _ h => ⟨_,p,h⟩)).mpr (necessary p)

theorem grow (per : ∀ w ∈ bs, Permitted w) (k : Sorted bs) (m : MaxTest bs)
    {rest : Blocks} (e : bs = cs ++ rest) (init : Admissible cs) : Admissible bs := by
  induction rest generalizing cs with
  | nil => rw [List.append_nil] at e;subst cs;exact init
  | cons w rest ih =>
    have h : w ∈ bs := e.symm ▸ List.mem_append_right cs List.mem_cons_self
    exact ih (cs:=cs ++ [w]) (by rw [List.append_assoc,List.singleton_append];exact e)
      (extend_max (per w h) (m e) (split_sorted (e ▸ k)) init)

theorem singleton (p : Admissible (w :: bs)) : Admissible [w] := by
  have y : Permitted w := ⟨_,p,List.mem_cons_self⟩
  obtain ⟨a,h,_⟩ := actual_total p
  obtain ⟨_,f,k⟩ := strict_first p h
  have e := (max_test (fun _ h => ⟨_,p,h⟩) p.2.1).mpr (strict_of_admissible p)
  exact single y h f (low_nil.mp (e (left:=[]) rfl _ (by rw [cuts y];exact k)))

theorem image (per : ∀ c ∈ w :: bs, Permitted c) :
    Admissible (w :: bs) ↔ Sorted (w :: bs) ∧ Check [w] ∧ Strict (w :: bs) := by
  refine ⟨fun p => ⟨p.2.1,checked.mpr (singleton p),strict_of_admissible p⟩,?_⟩
  rintro ⟨k,q,h⟩
  exact grow per k ((max_test per k).mpr h) (cs:=[w]) (rest:=bs) rfl (checked.mp q)

theorem sufficient (per : ∀ c ∈ w :: bs, Permitted c) (a : AnchorCheck w)
    (k : Sorted (w :: bs)) (s : Strict (w :: bs)) : Admissible (w :: bs) := by
  have p := per w List.mem_cons_self
  obtain ⟨_,y,f⟩ := p
  obtain ⟨t,⟨u,_⟩,_⟩ := member_run y f
  obtain ⟨_,q,i⟩ := strict_actual (per w List.mem_cons_self) u a
  have m := (max_test per k).mpr s
  exact grow per k m (cs:=[w]) (rest:=bs) rfl
    (single (per w List.mem_cons_self) u q (low_nil.mp (m (left:=[]) rfl _ i)))

end R5ZYZone
