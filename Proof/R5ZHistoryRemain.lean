import R5ZHistoryOrder
/-! 实取段在首次上取和最低补全后仍在本额以上，无须重验新高段。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d p q z i : ℕ} {A B P R T U : Stack} {a b c l : Column} {s Q : List Key}
    {D H F V E G J K : Forest} {o y r : ColAddr}

theorem last_raise (k : Last w l p J q H c R)
    (e : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T))) :
    forest [move w 1 l ++ (q,H)::c] ≤ forest [move w 1 (l ++ [(p,K)])] := by
  have u : Finish (A ++ P) (lastBit [] l p J) (forest ((l ++ [(p,K)])::T)) :=
    remove_pre (P := []) (B := P) (by simpa only [List.append_nil] using e)
  have v : original w [] l q H c R ≤ shift w 1 (forest ((l ++ [(p,K)])::T)) := by
    rw [← project_le,k.project]
    exact u.elim Eq.ge Closes.ext
  rw [Phys.shift_cols,List.map_cons] at v
  exact le_of_not_gt fun t => v.not_gt (head_lt t _ _)

theorem keep_high (er : Early x s) (n : Noninc (tokens (priceRow (x+1+B.length) c)))
    (high : Band (x+1+d) s (shift (x+1) d V).cols)
    (f : V.cols = B.map (move x 1) ++ a::R) (l : forest [a] ≤ forest [move x 1 c]) :
    TestHigh x s (x+1+B.length) c := by
  rw [PhysBT.shift_cols,f,List.map_append,List.map_cons] at high
  have r := high _ _ _ rfl
  rw [List.length_map,List.length_map,show x+1+d+1+B.length = x+1+B.length+1+d by omega] at r
  exact high_restore er (by omega) n l r

theorem high_result (er : Early A.length s) (t : Formed V)
    (high : Band (A.length+1+d) s (shift (A.length+1) d V).cols)
    (closed : Closes (A ++ [b]) (project A.length V) G) (n : Rows (A.length+1) G) :
    Scanned A.length s G.cols := by
  intro B a U m
  have rows : Noninc (tokens (priceRow (A.length+1+B.length) a)) := by
    apply (n _ _ _ (show Place _ _ _ _ (PhysBT.body (A.length+1+B.length) U) from ?_)).2
    cases G with
    | node T => change T = _ at m;rw [m];exact here _ _ _ _
  have ne : G ≠ Tree.empty := by rintro rfl;simp [Tree.empty,Tree.cols] at m
  obtain ⟨P,l,p,J,q,H,c,R,f,k,e⟩ := last_origin t (.inr closed) ne
  obtain ⟨K,_,_,u⟩ := finish_split e
  obtain ⟨T,y,tail⟩ := u.split
  rw [y,Tree.cols] at m
  rw [y] at e
  rcases locate m with ⟨W,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,h⟩
  · rw [original,List.map_append,List.map_cons,List.append_assoc,List.cons_append] at f
    exact keep_high er rows high (congrArg Tree.cols f) le_rfl
  · exact keep_high er rows high (congrArg Tree.cols f) (last_raise k e)
  rcases tail with rfl|rfl
  · simp at h
  have a' := new_high (by simp;omega : A.length < (A ++ [b]).length+P.length) s h
  rwa [show A.length+1+(P ++ [l ++ [(p,K)]] ++ W).length = (A ++ [b]).length+P.length+W.length+1 by
    simp;omega]

theorem Selection.high (sel : Selection A b s P V (Phys.body E r))
    (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (er : Early A.length s) (closed : Closes (A ++ [b]) (project A.length V) G)
    (n : Rows (A.length+1) G) : Scanned A.length s G.cols := by
  obtain ⟨y,u,f,_,sub⟩ := sel.at_source st get
  have t := Protect.shorter_formed (Protect.native_body_formed (std_inL std).2.1 y) sub.subset
  have h := native_band (s := s) std u f sub
  rw [List.length_append,List.length_append,List.length_singleton] at h
  exact high_result er (formed_back t) (h sel.run) closed n

end R5Z.History
