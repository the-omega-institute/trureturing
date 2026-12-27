using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class BiTagAxisMatchDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/BiTagAxisMatch";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight of the twenty-four original two-word bi-tag instructions can match in one fixed axis-local circuit.",
        H("Matching the original bi-tag instruction words"),
        Blocks(
            Paragraph(Text("Each row takes the original state code and symbol code as its two input words. A row scores one when both full output words equal the pair in the compiled biTagReference instruction table. The halt row uses the pair (0,13). The circuit may use any fixed twelve-bit constants, composition, packed XOR and halfword exchange. Shared nodes may feed both outputs. Unfolding each output along the finite acyclic graph gives the two fixed terms used in the statements.")),
            Describe.Lean(
                DescribeId.Create("score-le-eight"),
                DeclarationHandle.Create($"{Module}.score_le_eight"),
                H("Every fixed pair of terms matches at most eight rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On axis one, the input pair is constant within each of the two bands q < 4 and q ≥ 4. Each band can match only one pair of axis-one output digits. The lower band has one seven-row bucket and all its other buckets have at most five rows. Every upper-band bucket has at most three rows. When the lower band selects its seven-row bucket, counting distinct axis-zero input pairs in the combined buckets leaves at most eight possible hits. Two rows sharing such an input demand different axis-zero output pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-score-eq-eight"),
                DeclarationHandle.Create($"{Module}.exists_score_eq_eight"),
                H("One fixed circuit matches exactly eight rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Halfword exchange followed by composition gives a coordinatewise product on ordinary words. Over the four-element digit field, 1 + (x + a)³ is the indicator of x = a. Products of two indicators select the eight distinct axis-zero input pairs. Their coefficients are the axis-zero digits of the corresponding original instruction words. The state output keeps the middle digit of the input state, and the operation output has middle digit two. Both high halfwords and both axis-two digits are zero. The eight matched rows are (0,3), (1,1–3), (3,1–3), and (4,1)."))),
                DescribeRole.Theorem))));
}
