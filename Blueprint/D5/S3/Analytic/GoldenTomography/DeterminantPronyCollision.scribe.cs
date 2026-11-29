using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class DeterminantPronyCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can a full exterior determinant sweep recover all active poles?",
        H("A pole concealed by a two-port determinant"),
        Blocks(Describe.Lean(DescribeId.Create("determinant-prony-collision"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/DeterminantPronyCollision.determinant_prony_collision"),
            H("Equal determinants and unequal traces"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Place one positive residue at the middle pole on the first port. "
                    + "Split the same mass between the two outer poles on the second port. "
                    + "Choose the two positive weights so the second entry has a zero at the "
                    + "middle pole. It cancels the first entry's middle pole in the determinant.")),
                Paragraph(Text("A response with one outer pole per port has the same determinant "
                    + "and total residue matrix. The trace difference is strictly negative at "
                    + "every frequency above the outer poles. Complete numerical moments supply "
                    + "the exact Hankel and recurrence data used in the neighboring modules."))),
            DescribeRole.Theorem)),
        []));
}
