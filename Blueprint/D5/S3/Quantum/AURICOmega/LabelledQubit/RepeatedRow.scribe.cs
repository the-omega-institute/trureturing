using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class RepeatedRowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The deficit of the retained population coordinate admits a geometric bound under a constant acting row.",
        H("Approach to a pole under repeated identical rows"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("repeat-deficit"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_deficit"),
                H("Geometric deficit bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix any row j and any physical initial population q. For every natural time t under the constant acting " +
                        "row j, the deficit of coordinate j from one is nonnegative and at most (1 − q(j))(1 − q(j)/2)ᵗ.")),
                    Paragraph(Text("The retained population is nondecreasing. Its one-step gain from a population x on that axis is at least " +
                        "x(1 − x)/2, giving the geometric bound with the initial x = q(j)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repeat-tendsto-pole"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_tendsto_pole"),
                H("An occupied retained coordinate tends to one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix any row j and physical initial population q with q(j) > 0. Under the constant acting row j, its " +
                        "population coordinate j tends to one. The positive initial coordinate makes the contraction factor in the " +
                        "deficit bound strictly smaller than one."))),
                DescribeRole.Theorem))));
}
