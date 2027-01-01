import R5ZCantorShorter
import R5ZYZoneFlat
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
open R5Z.Failure (Local)
variable {w z l c : Word} {bs cs : Blocks}

def Internal (w : Word) := Double w ∧ ∃ t : Expr, t.val = 1 :: 2 :: w ∧ Local (code t) 2

theorem trim_local (h : Local A d) (n : ℕ) : Local (A.take n) d := by
  intro r L j k y
  have b := y.bound_end
  rw [take_n] at b
  exact h k (y.change ((take_same _ _).symm.restrict (by omega)))

theorem chunk_internal (u : Strong s) (q : Relative s) (mem : w ∈ chunks s) : Internal w := by
  obtain ⟨g,p,f,_⟩ := decompose u
  obtain ⟨a,b,y⟩ := List.append_of_mem mem
  let n := ((headWord s).val ++ a.flatten).length
  have z : 2 ≤ n := by simp [n,g];omega
  have eq : s.val.drop (2+(n-2)) = w ++ b.flatten := by
    rw [Nat.add_sub_of_le z,f,y,List.flatten_append,List.flatten_cons,← List.append_assoc]
    exact List.drop_left
  have b₀ := p _ mem
  obtain ⟨k,h,_⟩ := b₀
  have v : 2+(n-2) < len s := by
    have r := congrArg List.length eq
    rw [h,List.length_drop,List.length_append,List.length_cons] at r;unfold len;omega
  obtain ⟨t,_,e,c⟩ := four_suffix u q _ v (by rw [List.drop_eq_getElem_cons v,h] at eq;exact (List.cons.inj eq).1)
  refine ⟨p _ mem,Dynamics.take t (1 :: 2 :: w).length,?_,by rw [code_take];exact trim_local c _⟩
  change t.val.take _ = _
  rw [e,eq];exact List.take_left (l₁:=1 :: 2 :: w)

theorem member_internal (p : Admissible bs) (mem : w ∈ bs) : Internal w := by
  obtain ⟨f,k,s,j,h,q⟩ := p
  have y := join_letters h f k j
  unfold Letters at y;split at y
  · exact chunk_internal h q (y ▸ mem)
  next a =>
    obtain ⟨d,g,rfl⟩ := y
    rcases addCap_mem mem with rfl|m
    · obtain ⟨u,_,t,r,b,_⟩ := cap_spec ((decompose h).2.2.2.resolve_left a) (head_relative q) g
      exact ⟨u,t,r,b⟩
    exact chunk_internal h q m

theorem Internal.zone (i : Internal w) (z : Zone w m l) :
    ∃ s : Expr, s.val = 1 :: 2 :: unbias m l ∧ Relative s := by
  obtain ⟨h,t,y,q⟩ := i
  have pos := z.positive h
  have p := (input_raw y h).1.toThin
  obtain ⟨a,b,c,e,f,g⟩ := z
  let A := 1 :: 2 :: a
  let X := (A ++ m :: b) ++ (m+1) :: l
  have d : t.val = X ++ c := by rw [y,e];simp [X,A]
  let u := Dynamics.take t X.length
  have k : u.val = X := by change t.val.take _ = _;rw [d,List.take_left]
  have v : Letter.Thin u := by
    refine ⟨⟨_,k⟩,?_⟩
    have key := p.tail
    rw [d] at key
    rw [k];exact fun r => key (List.mem_append_left c r)
  exact zone_local v (by unfold u;rw [code_take];exact trim_local q _) (by simp [A]) k pos f g

theorem relative (p : Admissible bs) (mem : w ∈ bs) (h : (m,l) ∈ SupportY.scan w)
    (r : t.val = 1 :: 2 :: unbias m l) : Relative t := by
  obtain ⟨s,e,k⟩ := (member_internal p mem).zone (scan_zone h)
  rwa [show t = s from Subtype.ext (r.trans e.symm)]

theorem shape (h : (m,l) ∈ SupportY.scan w) (r : t.val = 1 :: 2 :: unbias m l) : R5Z.Thin.Shape t := by
  refine .inr ⟨⟨_,r⟩,?_⟩
  rw [r,List.tail_cons]
  obtain ⟨_,_,_,_,_,k⟩ := scan_zone h
  intro g
  obtain ⟨i,p,b⟩ := List.mem_map.mp ((List.mem_cons.mp g).resolve_left (by decide : ¬1=2))
  have := k i p;omega

end R5ZYZone
