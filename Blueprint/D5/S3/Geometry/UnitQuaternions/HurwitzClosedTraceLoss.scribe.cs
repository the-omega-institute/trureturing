using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzClosedTraceLossDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive averages of closed native words pay a trace deficit for retaining skew.",
        H("Trace loss in an average of native Hurwitz words"),
        Blocks(Describe.Lean(
            DescribeId.Create("native-closed-mean-trace-loss"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HurwitzClosedTraceLoss.trace_loss_of_mean"),
            H("Trace deficit bounds each retained skew coordinate"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Each word acts by repeated native quaternion conjugation on imaginary axes. "
                    + "Use an arbitrary finite list of words and nonnegative weights summing to one. For every coordinate "
                    + "of the mean matrix's axial skew vector, six times its absolute value is at most three minus the mean trace.")),
                Paragraph(Text("The existing word representation puts every term in one of the twelve signed cyclic frames. "
                    + "The identity has no deficit. A coordinate half-turn has deficit four and no skew. An order-three "
                    + "rotation has deficit three and every axial skew coordinate has absolute value one half. "
                    + "Linearity and the triangle inequality give the bound for the entire weighted word law.")),
                Paragraph(Text("For a normalized bilateral word fixing a registered base quaternion N, the equality "
                    + "aN = Nb identifies its tangent matrix in coordinates Ny with conjugation by the native right factor b. "
                    + "The closed-word comparison in the omega-unification book uses this representation."))),
            DescribeRole.Theorem))));
}
