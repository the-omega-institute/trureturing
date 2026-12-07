using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class PendantArmDeletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting the common root of two pendant arms with distinct first vertices leaves the disjoint sum of the two arm paths and the induced core. Deleting the closed neighborhood shortens each arm by one and restricts the core to nonneighbors of the root.",
        H("Root deletion and the two pendant paths"),
        Blocks(Describe.Lean(
            DescribeId.Create("pendant-arm-root-deletion"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion.deleteIso"),
            H("Root deletion and the two pendant paths"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Deleting the common root of two pendant arms with distinct first vertices leaves the disjoint sum of the two arm paths and the induced core. Deleting the closed neighborhood shortens each arm by one and restricts the core to nonneighbors of the root.")),
                Paragraph(Text("The moved deletion isomorphisms keep the same cores after transferring the shorter arm’s tip. The singleton case uses an empty path for the disappearing short arm. All four decompositions are used by terminalArm_transfer to instantiate independenceEval_arm_move."))),
            DescribeRole.Definition)),
        []));
}
