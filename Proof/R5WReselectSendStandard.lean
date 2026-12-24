import R5WCrossOpenCheck
import R5WLinkPricesActual
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WReselectSend
open OneY.PairPTO.ACA R5WCode R5WInternal R5WBlocks R5WBranches R5WHistory
open R5WChanges (child query)
open R5WRender (entire liftTo)
open R5WPool (level)
open R5WCrossOpen (line numAt gate)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m)

/-- 两个整块各在本层读取。回复和删长均只查孩子的可见栈。 -/
def Bill (s w t i k r j : N) :=
  (j < len R (get R s i) → R5WLinkPrices.Law R D s t k i j) ∧
  (Parent R (get R s t) k r → Reaches R (query R s t k) r i →
    Answer R (get R s t) (R.S k) (reply R (query R s t k) i) →
    W (indexOf D.compare.program) (child R s t k) (liftTo R i t (entire R w i (R5WChanges.count R s t k i))))

def Test (x s w v n d a b k r j : N) := Walk R x v n → R5WCrossStep.Follows R s v n →
  Listed R x (level R v n) s → Attached R s (level R v n) (line R v n) s →
  Listed R x (level R v d) w → Attached R w (level R v d) (line R v d) w →
  (d = n ∧ b < a ∨ d < n ∧ b ≤ gate R v d) → a < len R (line R v n) →
  k < len R (get R s (numAt R v n a)) → Bill R D s w (numAt R v n a) (numAt R v d b) k r j

open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R4Forest Encodable
open scoped R5WCode R5WBlocks.Standard
variable {E F G : Forest} {π ρ : Route} {p q : Line} {s w v n d a b k r j : Nat}

theorem entire_at (src : InL E) (c : Context E π p F) (h : a < F.cols.length)
    (ls : Listed StdM (code E) p.length s) (atS : Attached StdM s p.length (code F) s) (u : Nat) :
    entire StdM s (p.length+a) u = code (residual E ⟨π,a⟩ u) := by
  obtain ⟨ρ,q,G,f,eq,e,rfl⟩ := R5WRender.stack_std ls atS
  obtain rfl : F = G := enc_injective (encode_injective e)
  have stopEq : stop E ⟨π,a⟩ = stop E ⟨ρ,a⟩ := by
    have same (k) : a+k < stop E ⟨π,a⟩ ↔ a+k < stop E ⟨ρ,a⟩ := by
      rw [← present_iff src c h,← present_iff src f h,eq]
    have l := row_stop src (R5WBranches.mem c h)
    have t := row_stop src (R5WBranches.mem f h)
    change a < _ at l t
    have u := same (stop E ⟨π,a⟩ - a)
    have y := same (stop E ⟨ρ,a⟩ - a)
    omega
  rw [eq,R5WRender.entire_std src f h]
  simp only [residual,R5KRank.rows,c.atF,f.atF,stopEq]

theorem bill_std (std : IsStd E) (c : Context E π p F) (f : Context E ρ q G)
    (ha : a < F.cols.length) (hb : b < G.cols.length)
    (res : ColAddr.resolve 0 ⟨π,a⟩ (q.length+b) = some ⟨ρ,b⟩)
    (vis : Visible E s ⟨π,a⟩)
    (ls : Listed StdM (code E) p.length s) (atS : Attached StdM s p.length (code F) s)
    (lw : Listed StdM (code E) q.length w) (atW : Attached StdM w q.length (code G) w)
    (h : k < len StdM (get StdM s (p.length+a))) :
    Bill StdM D s w (p.length+a) (q.length+b) k r j := by
  have src := std_inL std
  have cur := c.current (List.getElem?_eq_getElem ha)
  have prev := f.current (List.getElem?_eq_getElem hb)
  have lt := ColAddr.resolve_lt res
  rw [c.number] at lt
  have first : get StdM s (p.length+a) = encode (R4Validity.col F.cols[a]) := by
    rw [← add_std,atS.2.2 a (by rw [R5WBranches.length];exact ha),cellAt ha]
  have second : get StdM s (q.length+b) = encode (R4Validity.col G.cols[b]) := by
    rw [get_std,vis _ _ res,prev];rfl
  refine ⟨fun l => R5WLinkPrices.law_std D lt.le second first l h,?_⟩
  intro par path ans
  rw [first,parent_std cur] at par
  let A : Exit := ⟨E,src,⟨π,a⟩,R5WBranches.mem c ha,k,r,par⟩
  have ask : query StdM s (p.length+a) k = encode (request s (p.length+a) F.cols[a] (k+1)) := by
    rw [query,first];rfl
  have route : A.reaches A.m (q.length+b) := by
    rw [ask,← c.number] at path
    have y := (vis.path src _ _ (parent_lt_num src.1 par) _).mp path
    rw [asks_cut cur] at y;exact y
  have hit : A.reply (q.length+b) = A.target := by
    rw [first,ask,reply_eq] at ans
    have eq := R5WChanges.answer_eq cur ans
    rw [reply_std (f.number b) lt.le (vis _ _ res),← c.number,asks_cut cur] at eq
    rw [Exit.reply,respEdge,res,Option.bind_some]
    exact encode_injective eq
  have key := same_exit A std route hit res
  unfold blockKey at key
  change relKey (ColAddr.num 0 ⟨π,a⟩) _ < relKey (ColAddr.num 0 ⟨ρ,b⟩) _ at key
  rw [c.number,f.number] at key
  have cut : R5WChanges.count StdM s (p.length+a) k (q.length+b) =
      cursor (actualKeys E ⟨ρ,b⟩) (cutQuery (actualKeys E ⟨π,a⟩) (k+1)) := by
    have old : actualKeys E ⟨ρ,b⟩ = (keys (q.length+b) G.cols[b]).map (fun x : Key => (↑x : WithTop Key)) := by
      rw [actualKeys,f.number,R4Validity.keys,List.map_map,prev];rfl
    rw [R5WChanges.count_std lt.le second first,old,← asks_cut cur,c.number]
    simp only [asks,cutQuery,R4Validity.keys,← List.map_take,cursor_nu,cursor_map (α := Key) (β := WithTop Key)
      WithTop.coe_strictMono,← cursor_eq_scanCount]
  rw [D.compare.std,show child StdM s (p.length+a) k = _ from entire_at src c ha ls atS (k+1),
    entire_at src f hb lw atW,cut,liftTo,diff_std,first_move]
  exact R5WChanges.shift_lt lt.le key

theorem test_std (std : IsStd E) : Test StdM D (code E) s w v n d a b k r j := by
  intro walk fl ls att lw atW pos ha hk
  obtain ⟨π,p,F,tr⟩ := R5WCrossOpen.trace walk fl
  have ⟨c,u,z,_,prev⟩ := tr
  rw [u,R5WBranches.length] at ha
  have vis := R5WCrossOpen.visible tr att ha
  rw [z] at ls
  rw [z,u] at att
  rw [numAt,z,add_std] at hk ⊢
  rcases pos with ⟨rfl,lt⟩|⟨lt,bnd⟩
  · rw [z] at lw
    rw [z,u] at atW
    rw [numAt,z,add_std]
    exact bill_std D std c c ha (lt.trans ha) ((ColAddr.resolve_spec ..).mpr
      ⟨.inr ⟨rfl,lt⟩,c.number b⟩) vis ls att lw atW hk
  obtain ⟨ρ,q,G,f,y,e,hb,res⟩ := prev d lt b bnd
  have hit := res a
  rw [e] at lw
  rw [e,y] at atW
  rw [numAt,e,add_std] at hit ⊢
  exact bill_std D std c f ha hb hit vis ls att lw atW hk
end
end R5WReselectSend
