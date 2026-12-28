import HContactBase

namespace CA.Fabric.Path
open Gate Gate.Node
set_option maxHeartbeats 2000000

abbrev RowSpan := {x // x ∈ Table.rows}

def network (s : Node.Streams) :=
  Table.rows.attach.flatMap (fun x => x.val.trips (Table.checked x.val x.property) (s x.val.id))

theorem bridge (s : Node.Streams) (z : Signal) :
    ((∃ x ∈ Table.rows.map Span.leftTag, z = Contact.signal s x) ∨
      (∃ t ∈ network s, z = t.part.emit)) ↔
    ((∃ x ∈ Table.rows.map Span.rightTag, z = Contact.signal s x) ∨
      (∃ t ∈ network s, z = t.part.receive)) := by
  constructor
  · rintro (⟨x,h,e⟩|⟨t,h,e⟩)
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      rcases (Table.routes_checked a ha (s a.id)).1 z |>.mp (.inl e) with r|⟨b,hb,r⟩
      · exact .inl ⟨_,List.mem_map_of_mem ha,r⟩
      · exact .inr ⟨b,List.mem_flatMap.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,hb⟩,r⟩
    · obtain ⟨⟨a,ha⟩,_,ht⟩ := List.mem_flatMap.mp h
      rcases (Table.routes_checked a ha (s a.id)).1 z |>.mp (.inr ⟨t,ht,e⟩) with r|⟨b,hb,r⟩
      · exact .inl ⟨_,List.mem_map_of_mem ha,r⟩
      · exact .inr ⟨b,List.mem_flatMap.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,hb⟩,r⟩
  · rintro (⟨x,h,e⟩|⟨t,h,e⟩)
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      rcases (Table.routes_checked a ha (s a.id)).1 z |>.mpr (.inl e) with r|⟨b,hb,r⟩
      · exact .inl ⟨_,List.mem_map_of_mem ha,r⟩
      · exact .inr ⟨b,List.mem_flatMap.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,hb⟩,r⟩
    · obtain ⟨⟨a,ha⟩,_,ht⟩ := List.mem_flatMap.mp h
      rcases (Table.routes_checked a ha (s a.id)).1 z |>.mpr (.inr ⟨t,ht,e⟩) with r|⟨b,hb,r⟩
      · exact .inl ⟨_,List.mem_map_of_mem ha,r⟩
      · exact .inr ⟨b,List.mem_flatMap.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,hb⟩,r⟩

#print axioms bridge
end CA.Fabric.Path
