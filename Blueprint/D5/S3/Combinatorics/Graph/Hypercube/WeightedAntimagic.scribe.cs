using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hypercube;

internal sealed class WeightedAntimagicDocument : IScribeDocumentDefinition
{
    private const string Endpoint =
        "D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic.deng_yu_cube";

    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/EdgeLabeling/dengyu2026weightedantimagic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted antimagic labelings of the three-dimensional cube.",
        H("The Deng–Yu cube case"),
        Blocks(Describe.Lean(
            DescribeId.Create("deng-yu-cube"),
            DeclarationHandle.Create(Endpoint),
            H("Every real weighting of the cube admits a separating labeling"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "For every real weight function on the eight Boolean vertices, there is a "
                    + "bijection from the twelve unordered cube edges to the integers 1 through 12. "
                    + "The weight at a vertex plus the sum of the labels of its incident edges is "
                    + "pairwise distinct across the vertices. This is the cube specialization of "
                    + "Deng–Yu Conjecture 1.3 in arXiv v1, page 3, "
                    + "as posed in [issue #43913](https://github.com/the-omega-institute/trureturing/issues/43913).")),
                Paragraph(Text(
                    "The three bits of each vertex index identify it with a vertex of the Boolean "
                    + "hypercube. The indexed edge table maps bijectively to the unordered one-bit "
                    + "adjacencies. Transport of the incidence sum counts each incident edge once.")),
                Paragraph(Text(
                    "Floor the real weights, subtract the floor at vertex zero, and reduce modulo 13. "
                    + "The certificate gives a legal labeling with eight distinct residues for every "
                    + "normalized weighting. Equality of two real scores would survive flooring because "
                    + "the added label sums are integers, and would then give a modular collision.")),
                Paragraph(Text(
                    "Six permutations of the cube axes transport vertices and labels together. "
                    + "Each nonzero scalar modulo 13 also permutes the legal labels, which represent "
                    + "the nonzero residues. Checked disjoint transitions cover all 28,561 four-digit "
                    + "prefixes with 495 representatives. The 2,197-bit suffix masks yield an actual "
                    + "row witness or use the checked zero-prefix certificate.")),
                Paragraph(Text(
                    "The theorem covers the three-dimensional cube. Conjecture 1.3 asks "
                    + "for the same property for every finite simple graph of minimum degree at least three."))),
            DescribeRole.Theorem))));
}
