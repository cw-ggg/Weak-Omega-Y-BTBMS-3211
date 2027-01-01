import R5ZHistPrefixSuffix
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem higherCover (h : Host A b) (o : Current A b t.before) (names : Borders (A.length+1) t.read)
    (w : Write A b t) (lo : Low A.length t) (cur : Current A b (t.result A.length))
    (min : forest (closeLevel A.length b) ≤ t.result A.length)
    (lt : t.fee < s) (k : KeyOK A.length s) (old : Higher A b t.fee t.read s)
    (d : Draw A.length b s (t.result A.length) P R V)
    (fin : Closes (A ++ [b]) (project A.length V) G) (gt : forest P < G) :
    ∃ g : Port, g.x = A.length ∧ g.s = s ∧ Protected g (A ++ [b]) G (forest P) := by
  obtain ⟨W,r⟩ := higher_part lo lt k d.layout d.earlier
  rw [List.append_assoc,List.cons_append] at r
  rcases afterCrown (by simp) (w.read.formed o.fit.1) w.close r.symm
    (first_crown k.2.2 k.2.1 b P) with z|⟨T,y,t0⟩
  · exact (gt.not_ge (lastFlat h k cur d fin min (List.prefix_append _ _) z)).elim
  have a : KeyOK A.length t.fee := ⟨w.key.2.1,w.key.2.2,w.key.1⟩
  obtain ⟨fixed,j,pos,same,raw⟩ := higherRaw h a k lt d.openGate.1 old names d.earlier y
  have b0 := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have gap : Gap A.length 1 (A ++ [b]) (receive A b t.fee) := ⟨b0.size.le,b0.len,b0.active⟩
  have f : Formed (forest P) := Protect.shorter_formed cur.fit.1 (by
    rw [d.layout];exact fun _ m => List.mem_append.mpr (.inl m))
  have c0 := cur.closed
  rw [← HistRun.unpack (t.result A.length)] at c0
  have se : Sealed (A ++ [b]) (forest P) := by rw [d.first];exact high_closed c0 (by simp) s
  obtain ⟨g,x,u⟩ := port_exists k
  have keep := fixedBack (g := g) gap f x.symm.le (by rw [u];exact k.2.2)
    (by rw [x,u];exact fixed)
  obtain ⟨i,z,v⟩ := raisePort g (1+P.length)
  rw [x,← Nat.add_assoc] at z
  rw [u] at v
  have high := suffixBound h k P t.fee gap (w.read.fit o.fit) (w.read.closed h.sound w.key.1 o.closed)
    se y t0 pos same raw z v
  have le := (beta_mono i (forest_prefix (D := forest _) (H := forest _) (List.prefix_append _ W))).trans high
  exact ⟨g,x,u,squeeze keep (rawBound h.sound cur d x u z v le fin) gt.le⟩
end R5Z.HistPrefix
