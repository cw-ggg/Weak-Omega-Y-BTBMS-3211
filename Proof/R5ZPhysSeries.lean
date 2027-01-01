import R5ZPhysLand
import R5ZGuarded

/-! 保护首截的水平递推。每个完整列都更新当前真实号和有效表。 -/
set_option autoImplicit false
namespace R5Z.Phys.Series
open R5Z.Guard
variable {α σ : Type} [LinearOrder α] (f : σ → Stop α) (step : σ → α → σ)
  {z : σ} {a b : α} {L T : List α}

def run (z : σ) (L : List α) : Option (List α) :=
  L.foldr (fun a (k : σ → Option (List α)) v =>
    match (f v).cut a with
    | some b => some [b]
    | none => (k (step v a)).map (a::·)) (fun _ => none) z

theorem run_cons (z : σ) (a : α) (L : List α) : run f step z (a::L) =
    match (f z).cut a with
    | some b => some [b]
    | none => (run f step (step z a) L).map (a::·) := rfl

theorem skipped (e : (f z).cut a = none) :
    run f step z (a::L) = (run f step (step z a) L).map (a::·) := by rw [run_cons,e]

theorem taken (e : (f z).cut a = some b) : run f step z (a::L) = some [b] := by rw [run_cons,e]

theorem skip (e : (f z).cut a = none) :
    finish (run f step z) (a::L) = a :: finish (run f step (step z a)) L := by
  rw [finish,skipped f step e,finish]
  cases run f step (step z a) L <;> rfl

theorem take (e : (f z).cut a = some b) : finish (run f step z) (a::L) = [b] := by
  rw [finish,taken f step e]; rfl

theorem lower (z : σ) (L : List α) : finish (run f step z) L ≤ L := by
  induction L generalizing z with
  | nil => exact le_rfl
  | cons a L ih =>
    cases e : (f z).cut a with
    | none => rw [skip f step e];exact List.cons_le_cons _ (ih _)
    | some b =>
      rw [take f step e]
      have t := ((f z).stop e).symm.trans_le ((f z).lower _)
      exact OY.consLe.mpr (t.lt_or_eq.imp_right fun h => ⟨h,le_of_not_gt (List.not_lt_nil _)⟩)

theorem again (e : run f step z L = some T) : run f step z T = some T := by
  induction L generalizing z T with
  | nil => contradiction
  | cons a L ih =>
    cases t : (f z).cut a with
    | none =>
      rw [skipped f step t] at e
      obtain ⟨v,r,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [skipped f step t,ih r];rfl
    | some b =>
      rw [taken f step t] at e
      cases e
      exact taken f step ((f z).kept t)

theorem mono (z : σ) : Monotone (finish (run f step z)) := by
  intro L T e
  induction L generalizing z T with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons a L ih =>
    cases T with
    | nil => exact ((List.nil_lt_cons _ _).not_ge e).elim
    | cons b T =>
      rcases OY.consLe.mp e with lt|⟨rfl,t⟩
      · have h := (f z).mono lt.le
        cases u : (f z).cut a with
        | none =>
          rw [skip f step u]
          have gt := (f z).above u lt
          cases v : (f z).cut b with
          | none => rw [skip f step v];exact OY.consLe.mpr (.inl lt)
          | some y => rw [take f step v];exact OY.consLe.mpr (.inl (gt.trans_eq ((f z).stop v)))
        | some x =>
          rw [take f step u]
          rw [(f z).stop u] at h
          cases v : (f z).cut b with
          | none =>
            rw [skip f step v]
            rw [(f z).stay v] at h
            exact OY.consLe.mpr (h.lt_or_eq.imp_right (fun eq => ⟨eq,le_of_not_gt (List.not_lt_nil _)⟩))
          | some y =>
            rw [take f step v]
            rw [(f z).stop v] at h
            exact singleton_le.mpr h
      cases v : (f z).cut a with
      | none => rw [skip f step v,skip f step v];exact List.cons_le_cons _ (ih _ t)
      | some y => rw [take f step v,take f step v]

def scan (z : σ) : Stop (List α) where
  cut := run f step z
  lower := lower f step z
  kept := fun ⦃_ _⦄ e => again f step e
  mono := mono f step z

end R5Z.Phys.Series
