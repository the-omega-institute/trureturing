using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.KineticMoments;

internal sealed class KineticStressBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The principal stress differences determine the least common pressure trace.",
        H("Common pressure trace for a prescribed kinetic stress difference"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-kinetic-pressure-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/KineticMoments/KineticStressBudget.pressure_trace_iff"),
                H("Sharp pressure trace for two nonnegative lists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Two nonnegative pressure lists with the same trace can have a prescribed difference precisely when the difference sums to zero and its absolute sum is at most twice the trace.")),
                    Paragraph(Text("The positive and negative parts give the smallest feasible common trace. Distributing the extra trace equally across all coordinates gives a pair for every larger trace.")),
                    Paragraph(Text("For symmetric particle stresses, use the eigenbasis of the prescribed difference. The diagonal entries of the two positive semidefinite pressures in that basis give the necessary lists, and diagonal matrices built from the witnesses give a sufficient pair. An independent replay checks pressure saturation, a periodic collisionless shear, and its linearized differential tide. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1893"))),
                DescribeRole.Theorem)), []));
}
