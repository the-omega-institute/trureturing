using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Native;

internal sealed class Q61NativeGuardsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards";
    private const string Digest =
        "Injective native phase dynamics with consumed literal matrix guards.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Injective two-below-angle phase dynamics and consumed guards"),
        Blocks(
            Paragraph(Text("The game is due to Meyerovitch and Young; the construction is "
                + "Lemma 213.1 at Theory revision f7793740bb84fe42c7b0242c5f57b55d00445f38. "
                + "Rows are Bob source states and columns are destinations. Y permutes both "
                + "indices. All eleven Alice edges have duration one, and all forty-five "
                + "preparation costs are retained. Each one-edge certificate proves a lower "
                + "bound for all nine competitors and supplies an attaining predecessor for "
                + "each destination. Q61Native/Returns composes these certificates and proves "
                + "the actual reachable-row induction and physical suffix residual. The phase dynamics below are unbounded; the finite matrix guards are consumed support, not independent positive certificate results.")),
            Describe.Lean(
                DescribeId.Create("exact-chamber-fixture"),
                DeclarationHandle.Create(Module + ".fixture_chamber"),
                H("Strict bounds supporting the unbounded phase induction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put s = sqrt(2), t = 1/4 + 2s/15, r = 1/5, "
                    + "b = 1/2 + s/5, v = 1/25 and ell = 1/3. Write d = t−r, e = b−v, "
                    + "c = 3b−2, h = 1−d−e, W = c+h, cut = ell+h and top = ell+W. "
                    + "The four consumed bounds c > 0, h > 0 and ell < z0 < top hold. "
                    + "The proof bounds the positive root between 7/5 and 10/7."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-word-lengths"),
                DeclarationHandle.Create(Module + ".physical_lengths"),
                H("Physical lengths consumed by the same-clock construction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("I has two edges, P and M each have ten, "
                    + "and E = IP has twelve. Each critical-return bracket contributes two "
                    + "physical edges."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phase-interval"),
                DeclarationHandle.Create(Module + ".clockPhase_mem"),
                H("Every recursively selected phase remains in the physical interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every natural n, clockPhase(n) lies in the closed interval [ell,top]. Start at z0, choose P below cut and M at or above cut. No circle identification of endpoint rows is made."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phase-counted-formula"),
                DeclarationHandle.Create(Module + ".clockPhase_formula"),
                H("The phase is the counted sum of actual branch increments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every natural n, clockPhase(n) = z0 + n*c - clockMCount(n)*width. The count follows exactly the same branch condition as the phase recursion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phase-injective"),
                DeclarationHandle.Create(Module + ".clockPhase_injective"),
                H("The all-natural phase sequence is injective"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all natural m and n, equality of clockPhase(m) and clockPhase(n) implies m = n. Integer linear independence over the positive square root of two forces both coefficients to vanish; the resulting integer equations determine the index."))),
                DescribeRole.Theorem))));
}
