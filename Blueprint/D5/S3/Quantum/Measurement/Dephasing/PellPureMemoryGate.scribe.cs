using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class PellPureMemoryGateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/Dephasing/PellPureMemoryGate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-height pure memory and repeated Pell gate reads",
        H("Sharp return probability"),
        Blocks(
            Paragraph(Text("The observer starts with a pure memory slot and the first data coordinate. "
                + "The exact output data ray is (1,1). The book requests the arithmetic and "
                + "measurement claims for this gate at "
                + "https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407895165.")),
            Entry("miss-bound", "Lower bound at any finite memory dimension", "joint_gate_lower",
                "Clearing the prepared output column at height H gives pairs of equal integer "
                + "coordinates. Unit norm of that column makes twice the sum of their squares equal H squared. "
                + "If every other slot had zero amplitude, this equality would rationalize the "
                + "square root of two. At least one integer square outside the prepared slot "
                + "contributes two over H squared to the miss probability."),
            Entry("gate-square", "Two-use turn of the joint gate", "gate_norm_and_square",
                "The memory numerator squares to its scalar norm and the data numerator "
                + "squares to twice the quarter-turn matrix. The Pell relation makes the "
                + "normalized gate rational and orthogonal. Two uses fix the memory and apply "
                + "the quarter turn to the data."),
            Entry("pell-attainment", "Pell family with least denominator", "pell_family_attains",
                "The positive Pell parameters advance from (1,1) by (a,d) mapped to "
                + "(3a+4d,2a+3d). Every entry clears at 2d, and one entry is 1/(2d). "
                + "The gate has the required data ray and attains the miss bound at that height."),
            Entry("schedule", "Repeated projective reads", "actual_schedule_miss",
                "The proof follows the actual projected data branches. An even gap preserves "
                + "the memory slot. An odd gap flips it with probability epsilon = 2/(2d)^2 "
                + "for any data branch. Summing their unnormalized Born weights gives the "
                + "binary transition on the memory marginal. For k odd gaps the miss is "
                + "(1-(1-2 epsilon)^k)/2. At (a,d)=(7,5), a single gap of length two "
                + "gives zero miss and two gaps of length one give 49/1250."))));


    private static DocumentBlock Entry(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
