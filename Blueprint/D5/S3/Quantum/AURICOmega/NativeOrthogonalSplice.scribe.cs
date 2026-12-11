using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class NativeOrthogonalSpliceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/NativeOrthogonalSplice";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Characterize the rational inputs on which the chosen one- and two-gate routes agree as signed quaternions.",
        H("A native orthogonal splice with two positive half overlaps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-splice-plane"),
                DeclarationHandle.Create(Module + ".signed_splice_iff"),
                H("The signed coincidence plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The two-gate route uses addresses 195 and 231 in that order. "
                        + "The direct route uses address 462. A signed coincidence holds exactly on the rational "
                        + "plane where both the j and k coordinates are the negative of the real coordinate.")),
                    Paragraph(Text("Expand the existing bilateral action in the four rational coordinates. "
                        + "Equality of the real and j outputs gives the two plane equations. Substitution "
                        + "then verifies equality of all four outputs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-splice-guards"),
                DeclarationHandle.Create(Module + ".signed_splice_guards"),
                H("Signed overlaps on the unit section"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A unit input on the coincidence plane has unit intermediate and terminal outputs. "
                        + "Both consecutive signed overlaps are one half, and the direct signed overlap is zero.")),
                    Paragraph(Text("In plane coordinates the unit condition is w² + 3x² = 1. The two consecutive "
                        + "pairings reduce to half that quadratic form, while the direct pairing cancels exactly.")),
                    Paragraph(Text("The formalization target is recorded at "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/1965 ."))),
                DescribeRole.Theorem))));
}
