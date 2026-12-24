using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class RationalPoleIndependenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A prioritized pole criterion for linear independence of rational functions.",
        H("Rational-function independence from pole orders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rational-pole-independence"),
                DeclarationHandle.Create("D5/S3/Analytic/RationalPoleIndependence.linearIndependent_of_poles"),
                H("Distinct local pole orders separate a rational family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assign each rational function a finite pole, its positive order and a priority. At that pole, a different function of equal or lower priority has either the same pole with lower order or is regular there.")),
                    Paragraph(Text("In a nonzero finite relation, choose a summand with maximal priority among those with nonzero coefficients. At its assigned point the adic valuation has a strict maximum, since a nonzero scalar does not change the valuation. The valuation of the sum then equals the nonzero maximum, which contradicts a zero sum.")),
                    Paragraph(Text("For integrated radiation observations, put the delayed weights above the asymptotic weights in priority, and order the delayed weights at each time by derivative order. The two asymptotic weights are assigned the point zero with pole orders five and three. [Integrated stress experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3386)"))),
                DescribeRole.Theorem)
        ), []));
}
