using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class LadderCut3ShellingDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/agarwalbasakdubeyghosh2026laddercuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit pure shelling of rank 2n − 3 for the three-cut complexes of circular and Möbius ladders at every n ≥ 5.",
        H("Shelling the three-cut complexes of circular and Möbius ladders"),
        Blocks(Describe.Lean(
            DescribeId.Create("circular-and-mobius-ladder-three-cut-shellability"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.sourceCut3_shellable"),
            H("The three-cut complex is pure shellable of rank 2n − 3 for both seams"),
            StatementSource.FromAuthor(Disp(Seq(
                Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Esc,
                Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Grp(OpenBrace, D(0), Comma, D(1), CloseBrace), Comma, Esc,
                D(5), Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp,
                Operatorname, Grp(F.Id("IsPureShellableOfRank")), Open,
                DeltaLower, Underscore, Grp(D(3)), Open,
                F.Id("G"), Underscore, Grp(F.Id("n")), Caret, Grp(F.Id("t")), Close, Comma, Sp,
                D(2), F.Id("n"), Minus, D(3), Close))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("This is the k = 3 case of Question 9.3. The Boolean seam parameter is false for the circular ladder (t = 0) and true for the Möbius ladder (t = 1). The result holds for both seams at every n ≥ 5, regardless of bipartiteness. Delivery issue #43649.")),
                Paragraph(Text("The vertices are the two physical rows a and b in columns 0 through n − 1. The facets are complements of triples that induce a disconnected subgraph. On three vertices this means that the triple induces at most one edge. The Lean model records the nonempty subfaces. Pure shellability of rank 2n − 3 gives a nonempty finite enumeration of all facets with exactly 2n − 3 vertices each.")),
                Paragraph(Text("Order the vertices a₀, a₁, …, aₙ₋₁, bₙ₋₁, …, b₀. Group triples by their least vertex u and order these blocks by u. Within each block, rank the two remaining vertices by putting nonneighbors of u first and neighbors second, using the vertex order to break ties. In the block u = a₁, put the seam neighbor q of a₀ ahead of both groups. Sort each pair by this rank and compare the sorted pairs lexicographically.")),
                Paragraph(Text("The seam neighbor q is aₙ₋₁ in the circular ladder and bₙ₋₁ in the Möbius ladder. Move the single triple E = {a₁, b₀, q} to the end of the entire order. This triple is the independent neighborhood of a₀. The promotion of q supplies exchanges within the a₁ block, where q misses both later neighbors of a₁. Taking complements in the resulting order enumerates each facet once.")),
                Paragraph(Text("For every i < j, the order gives an index ℓ < j and a vertex w ∈ Fⱼ ∖ Fᵢ such that Fⱼ ∖ Fℓ = {w}. Thus Fⱼ ∩ Fℓ is the ridge Fⱼ ∖ {w} and contains Fᵢ ∩ Fⱼ. This is the pure shelling criterion because every face of Fⱼ in the earlier union is contained in a ridge of Fⱼ in that union.")),
                Paragraph(Text("On deleted triples S before T, the exchange finds U before T and w ∈ S ∖ T with U ∖ T = {w}. The proof handles ordinary triples in different minimum-vertex blocks, ordinary triples in the same block, and the final triple E. In the final case, an admissible earlier triple has a vertex outside E and different from a₀. Only a₀ is adjacent to all of E, so that vertex misses a member of E and admits a replacement that stays earlier."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("agarwal-basak-dubey-ghosh-ladder-cut3-shellability"),
                ResolutionKind.Proved)))));
}
