using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Native;

internal sealed class Q61NativeGuardsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards";
    private const string Digest =
        "Literal quadratic matrices and attained one-edge guards for native returns.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Literal matrices and one-edge certificates for two below-angle returns"),
        Blocks(
            Paragraph(Text("The game is due to Meyerovitch and Young; the construction is "
                + "Lemma 213.1 at Theory revision f7793740bb84fe42c7b0242c5f57b55d00445f38. "
                + "Rows are Bob source states and columns are destinations. Y permutes both "
                + "indices. All eleven Alice edges have duration one, and all forty-five "
                + "preparation costs are retained. Each one-edge certificate proves a lower "
                + "bound for all nine competitors and supplies an attaining predecessor for "
                + "each destination. Q61Native/Returns composes these certificates and proves "
                + "the closed interval identities and physical suffix residual.")),
            Describe.Lean(
                DescribeId.Create("exact-chamber-fixture"),
                DeclarationHandle.Create(Module + ".fixture_chamber"),
                H("The exact fixture lies inside the strict chamber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put s = sqrt(2), t = 1/4 + 2s/15, r = 1/5, "
                    + "b = 1/2 + s/5, v = 1/25 and ell = 1/3. Write d = t−r, e = b−v, "
                    + "c = 3b−2, h = 1−d−e, W = c+h, cut = ell+h and top = ell+W. "
                    + "All twenty-three strict inequalities in the expanded chamber hold. "
                    + "The proof bounds the positive root between 7/5 and 10/7."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-edge-count"),
                DeclarationHandle.Create(Module + ".edge_count"),
                H("Eleven physical Alice edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Four critical edges, four critical preparations, the "
                    + "forced return, loop and identity preparation give exactly eleven edges."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-word-lengths"),
                DeclarationHandle.Create(Module + ".physical_lengths"),
                H("Literal physical lengths of the five native words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("I and S each have two edges, P and M each have ten, "
                    + "and E = IP has twelve. Each critical-return bracket contributes two "
                    + "physical edges."))),
                DescribeRole.Theorem))));
}
