using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class PendantArmDeletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For two pendant arms, deleting the common root reduces the decomposition to the arm paths and the induced core. The grafted graph induced on the pre-move core equals the original graph induced on that core.",
        H("Root deletion and the two pendant paths"),
        Blocks(Describe.Lean(
            DescribeId.Create("pendant-arm-root-deletion"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion.graft_induce_core"),
            H("Grafting preserves the induced core"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For hb : 1 ≤ b and root r, the graph grafted from T and the path Y.path (Fin.last b), induced on core X Y, equals T induced on core X Y.")),
                Paragraph(Text("The moved deletion isomorphisms keep the same cores after transferring the shorter arm’s tip. The singleton case uses an empty path for the disappearing short arm. All four decompositions are used by terminalArm_transfer to instantiate independenceEval_arm_move."))),
            DescribeRole.Theorem)),
        []));
}
