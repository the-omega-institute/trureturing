using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPRelativeShellBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal relative shell budget",
        H("Actual carrier relative shell certificates"), Blocks(
            Describe.Lean(DescribeId.Create("literal-omitted-shell-prefix-false"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRelativeShellBudget.literal_omitted_shell_prefix_false"),
                H("Omitted actual meridians have no exterior shell prefix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the size-fifteen support and the eight new size-sixteen connected two-cores, the literal alternating owner word cannot have the required cyclic exterior shell prefix if its owner is omitted. The test consumes the protected actual face permutation and orbit rows."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-relative-shell-included-owner"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRelativeShellBudget.literal_relative_shell_included_owner"),
                H("Compressed dual curvature forces an included actual shell owner"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("From finite numerical dual Euler, degree, and boundary-arc hypotheses, the shell count forces one exterior arc with at most three internal edges. If such exterior prefixes lie in the selected actual support, the literal omitted-meridian certificate forces owner zero, six, or twenty. This is the compressed diagram arithmetic interface, not a native construction of arbitrary topological disk diagrams or a formal proof of universal-cover injectivity; those are the companion written geometry."))), DescribeRole.Theorem))));
}
