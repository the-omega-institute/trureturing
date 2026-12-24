using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9CochainObstructionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CochainObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A signed cochain obstruction for P12-128",
        H("The Q9 a=12 boundary certificate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-cochain-filling-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The P12-128 filling claim"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The proposition asserts existence of an integer ternary "
                    + "function T supported on exactly 22 rank-three masks, with "
                    + "lowerBoundary T = 3P on all 512 masks. The target P is the "
                    + "actual lower boundary of the four unit triples 012, 345, "
                    + "678, and 036. No facet restriction is imposed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("q9-cochain-obstruction"),
                DeclarationHandle.Create(Module + ".q9_cochain_obstruction"),
                H("No 22-term rank-three ternary filling exists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The target is the actual signed lower boundary equation "
                        + "DT = 3P for P = D[012] + D[345] + D[678] + D[036]. "
                        + "The certificate repeats the directed cycle signs inside "
                        + "the three blocks and assigns -1 to all nine edges from "
                        + "{0,1,2} to {6,7,8}; every other cross-block edge has value zero.")),
                    Paragraph(Text(
                        "Using Q9MixedPotential.lower_boundary_pairing and the "
                        + "ternary coefficients from Q9IntegerBallObstruction.Ternary, "
                        + "signed adjunction gives 3 times the certificate pairing "
                        + "at most N + 2r, where N is support size and r counts "
                        + "supported exceptional block triangles. The exact pairing "
                        + "is 10, the three block triangles are the only rank-three "
                        + "columns with absolute price 3, and every other rank-three "
                        + "column has absolute price 1. Thus r <= 3, and a 22-term filling "
                        + "would force 30 <= 28.")),
                    Paragraph(Text(
                        "This excludes the specified P12-128 filling in the a=12 "
                        + "analysis for Hong, Wu and Xia Problem 2. It does not "
                        + "classify all a=12 targets or settle the full problem. "
                        + "Sources: Q9MixedPotential and Q9IntegerBallObstruction; "
                        + "Requests #1924, comment 7626778751."))),
                DescribeRole.Theorem)),
        []));
}
