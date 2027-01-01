import R5ZRaiseSelfYTree

/-! 同一价格列按相应双册回装，所得原生词服从普通换名轨迹。 -/
set_option maxHeartbeats 2200000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY
open R5Z.Cantor.Codec (words words_ok word_ready)
open R5Z.Letter (Word Blocks)
open R5ZRenameY (Walk)
open R5ZRaiseHighY (Tables)
variable {R : Word → Word → Prop} {w p u v : Word} {bs xs ys : Blocks} {b c : Books}
variable {g : Zones} {ts : List Tree} {n : ℕ}

theorem Corresponds.scan (a : Corresponds R b c) (o : Tables c) (l : Legal true p g)
    (big : Above 6 (render g))
    (ok : ∀ q ∈ packets g, Graph q.1 q.2 (forest q.1 q.2))
    (d : ∀ t ∈ ts, Named.height t ≤ n)
    (k : List.Forall₂ (Named.Shared words Y words Y b c)
      ((packets g).map (fun q => forest q.1 q.2)) ts) :
    Walk R p (render g) (render (update g (ts.map (writeAt n)))) := by
  induction l generalizing ts with
  | nil => exact .done _
  | @keep p g x m h j _ ih =>
    change m+2 < x at j
    exact .keep h (by omega) (ih (fun _ y => big _ (.tail _ y)) ok d k)
  | @hole p g m ds v q h s _ ih =>
    rw [render_hole,above_append] at big
    have l : 4 ≤ m := by
      obtain ⟨_,⟨_,e⟩,_,_⟩ := q.data
      have := big.1 (leading m ds) (by rw [e];simp)
      have := (R5ZRaiseGridY.lead_range m ds).2
      omega
    change List.Forall₂ _ (forest ds v :: _) _ at k
    cases k with
    | @cons _ t _ ts z j =>
      obtain ⟨_,f,y,_⟩ := z
      obtain ⟨es,x,r⟩ := form_iff.mp (show R5ZTreeY.Form t from
        ⟨fun _ i => o.real _ (R5ZRaiseHighY.head_subset o y i),y.2⟩)
      have original := ok (ds,v) List.mem_cons_self
      obtain ⟨children,low⟩ := a.graph original r f.1 y.1
      have rest := ih big.2 (fun _ k => ok _ (.tail _ k)) (fun _ k => d _ (.tail _ k)) j
      rw [List.map_cons,r.write (d _ List.mem_cons_self)]
      exact packet_walk children q.pieces r.data.1 q.point r.data.2.1 low l h s rest

theorem Corresponds.decode (a : Corresponds R (book w) c) (s : Stage w u v ys xs) :
    ∃ ts, Named.demote words c ys = some ts ∧ Named.Equivalent words Y words Y (book w) c (trees w) ts := by
  have i := input s.head.1
  obtain ⟨us,h,l⟩ := Named.indexed word_ready i.toInput
  obtain ⟨ts,r⟩ := l.realize words_ok words_ok a.tables
  have k := l.fit words_ok Named.words_order i.depth i.ordered
  have q := s.price
  rw [prices,Named.promote,h,Option.bind_some] at q
  refine ⟨ts,r.demote_all words_ok (a.tables.sizes ▸ k) ?_,a.tables.sizes,a.tables.counts,_,l,r⟩
  rw [←a.tables.sizes];exact q

theorem Corresponds.install (a : Corresponds R (book w) c) (o : Tables c)
    (s : Stage w u v ys xs) (k : bs = [] ∨ Letter.Admissible bs) (j : raisedRestore bs = base u) :
    ∃ z, demote c bs = some z ∧ Walk R [1,2] w z := by
  obtain ⟨ts,t,e⟩ := a.decode s
  obtain ⟨q,h,_⟩ := R5ZRaisedY.reread s.head.1 s.read s.native
  have out : demote c bs = some (installTrees (fuel ys) (atHead true w) ts) := by
    rw [demote,rejoin k,j,←s.body,h,t,Option.map_some,q,installTrees,clear_update];rfl
  refine ⟨_,out,?_⟩
  obtain ⟨g,b,l,y⟩ := actual s.head.1 true
  obtain ⟨_,m,r⟩ := s.head.2
  rw [(List.cons.inj (m.symm.trans y)).2] at r
  have pair := e.shared_rows words_ok Named.words_order (input s.head.1)
  rw [trees,b] at pair
  have p := a.scan o l r (fun q n => (real_packet s.head.1 (ds:=q.1) (v:=q.2)
    (by rw [b];exact n)).1) (n:=fuel ys) (fun _ n => fuel_ok t n) pair
  rw [b,y];exact .keep (m:=2) rfl (by decide) p

end R5ZRaiseSelfY
