using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class IntervalReadoutSignDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal squared interval readouts agree on an open chart when the common late slope varies locally.",
        H("Sign recovery for interval readouts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("interval-readout-sign"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/IntervalReadoutSign.interval_readout_eq_of_squared_eq"),
                H("Recovering an interval readout from its square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On an open chart of real pairs (q, δ), compare two readouts Aⱼ(δ) + Pⱼ(q + 2δ) − Pⱼ(q). The stationary terms Aⱼ are continuous and the primitives Pⱼ are differentiable. All upper endpoints lie in a late interval where the two derivatives equal the same slope. The slope is constant on no neighborhood of any point in that interval. If the readouts have equal squares everywhere on the chart, the readouts agree everywhere there.")),
                    Paragraph(Text("An unequal pair of values would force the readouts to sum to zero throughout an open neighborhood. The derivative in q then expresses twice the common upper-endpoint slope as the sum of the two lower-endpoint derivatives. Keeping q fixed and varying δ forces the upper-endpoint slope to be constant near the original upper endpoint.")),
                    Paragraph(Text("The radiation experiment obtains this interval readout by angular averaging the equal-time two-point covariance. The connected Wick-square correlation supplies its square. The written proof identifies the common late slope from the radiation trace and applies the sign conclusion to recover the covariance. [Wick-square pair reconstruction](https://github.com/the-omega-institute/trureturing-experiments/pull/3184)"))),
                DescribeRole.Theorem)
        ), []));
}
