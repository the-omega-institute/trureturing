using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Native;

internal sealed class Q61NativeReturnsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns";
    private const string Digest =
        "Literal native return identities and a common suffix on closed intervals.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Two below-angle native returns on closed intervals"),
        Blocks(
            Paragraph(Text("The game and Questions 6.1–6.2 are due to Meyerovitch and Young. "
                + "The construction is Lemma 213.1 at Theory revision "
                + "f7793740bb84fe42c7b0242c5f57b55d00445f38. This module proves its exact "
                + "positive-embedding square-root-of-two fixture. Alice has eleven duration-one "
                + "physical edges; Bob retains every ordered transition on three states. "
                + "Y permutes both matrix indices, and all forty-five preparation costs remain present. "
                + "The recurrence minimizes over Bob's whole responding walk for each fixed Alice word. "
                + "https://arxiv.org/html/2603.21449v1#S6")),
            Describe.Lean(
                DescribeId.Create("identity-return"),
                DeclarationHandle.Create(Module + ".I_return"),
                H("The two-edge I return fixes the chart phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the raw chart L(z) = (0,z+d,z). I = X+ R has "
                    + "two physical edges. For every z in the closed interval [ell,top], "
                    + "its full output is (−t/3) times the all-ones row plus L(z). "
                    + "Finite certificates check all nine competitors at each edge of each endpoint "
                    + "calculation. The full min-plus product and the existing two-endpoint "
                    + "reconstruction theorem extend those checks to every real z in the interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("below-cut-return"),
                DeclarationHandle.Create(Module + ".P_return"),
                H("P translates the lower closed interval by c"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each bracket is a critical edge followed by R. The legal "
                    + "ten-edge word P = [Y−][Y+][X+][Y−][X+] sends L(z) to gP + L(z+c) "
                    + "for every z in [ell,cut], where gP = (2−3b−2t)/3 is the true common scalar. "
                    + "Every raw coordinate is retained, including at cut."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("above-cut-return"),
                DeclarationHandle.Create(Module + ".M_return"),
                H("M translates the upper closed interval by minus h"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The legal ten-edge word M = [Y+][Y−][X+][X+][X+] "
                    + "sends L(z) to gM + L(z−h) for every z in [cut,top], "
                    + "where gM = (1−2b−3t)/3. The left endpoint belongs to this interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("distinct-closed-contacts"),
                DeclarationHandle.Create(Module + ".contact_returns"),
                H("The two contact outputs are distinct physical rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At cut, both native words satisfy their closed-interval "
                    + "identities. Their normalized outputs are L(top) and L(ell), respectively, "
                    + "and these rows are unequal. The proof makes no identification of the "
                    + "physical interval endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-zero-entry"),
                DeclarationHandle.Create(Module + ".entry_output"),
                H("A twelve-edge word reaches the chart from the actual zero row"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The legal word E = IP has twelve physical edges and maps "
                    + "the free-start zero row to gE + L(z0), with z0 = 2b−1 and gE = −t−1/3. "
                    + "The chamber puts z0 strictly between ell and top."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-entry-payoff"),
                DeclarationHandle.Create(Module + ".entry_value"),
                H("The actual free-start and free-end Bob payoff of entry"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The minimum over whole responding Bob walks to E is "
                    + "exactly −t−1/3. The least raw chart coordinate is zero, so the common "
                    + "scalar gE is the actual payoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-entry-normalization"),
                DeclarationHandle.Create(Module + ".entry_normalized"),
                H("Subtracting the actual entry payoff recovers its chart row"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract matrixMinimum(matrix,E) from every coordinate "
                    + "of the actual zero-start endpoint row. The resulting row is exactly "
                    + "L(z0), with z0 = 2b−1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("full-raw-suffix"),
                DeclarationHandle.Create(Module + ".suffix_return"),
                H("One legal suffix reads every phase on the closed chart interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For S = X− R and every z in [ell,top], the full raw "
                    + "output is (f(z),f(z),z+(1−t)/3), where f(z) = z+d−1+(1−t)/3. "
                    + "This includes the third raw coordinate as well as both minimal coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-suffix-residual"),
                DeclarationHandle.Create(Module + ".physical_suffix_residual"),
                H("The same physical suffix has residual payoff with slope one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any legal prefix pre from A to A whose actual zero-start "
                    + "endpoint row is gain + L(z), with z in [ell,top], the difference between "
                    + "the whole-Bob minimum of pre followed by S and that of pre is exactly f(z). "
                    + "This is conditional on the stated actual reached row; it does not assert "
                    + "that every phase is reachable. The general five-parameter chamber, infinite "
                    + "orbit and density, fixed-clock state bounds, itinerary rates and the "
                    + "unrestricted original Questions 6.1–6.2 remain outside this module."))),
                DescribeRole.Theorem))));
}
