using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class CoordinateAffinePredictionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffinePrediction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact weighted success and optimal observations for prediction of coordinatewise affine maps.",
        H("Predicting a coordinatewise affine map from one linear observation per axis"),
        Blocks(
            Describe.Lean(DescribeId.Create("affine-coefficient-observation"),
                DeclarationHandle.Create(Owner + "observe"), H("Fixed linear observations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An unknown map has a slope and an offset on each axis. The observation applies a fixed scalar linear form to each pair, before the query is known. A deterministic decoder sees the query and this whole observation and predicts the whole output vector."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-prediction-score"),
                DeclarationHandle.Create(Owner + "score"), H("Weighted correct predictions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a finite field, all choices of the coefficient pairs have equal weight. Each query has a nonnegative integer weight. It contributes that weight once for each choice of coefficients on which the entire prediction is correct."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-prediction-fixed-optimum"),
                DeclarationHandle.Create(Owner + "optimal_fixed"), H("Exact optimum for a fixed observation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write q for the field size and n for the number of axes. At a query x, count the axes c where the nonzero observation row is proportional to the evaluation row at x. The weighted optimum sums the query weights times q to the power n+c. One decoder attains that count at every query, including with zero observation rows or an empty axis set.")),
                    Paragraph(Text("After expressing each offset using the target output and the slope, the observation coefficient of the slope is u−vx. If this residual is nonzero, the observation and target recover the slope. Otherwise a free slope is retained, with one extra free target value on each matched axis. These data encode all correct coefficient choices injectively. Predicting the observed value divided by v on matched axes and zero elsewhere realizes every such encoding."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-prediction-optimal-observation"),
                DeclarationHandle.Create(Owner + "optimal_observation"), H("A single evaluation attains the global optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose an evaluation point maximizing the sum of query weights times q to the number of coordinate matches. The maximum weighted score is this largest sum multiplied by q to the number of axes. If any query weight is positive, an observation is optimal exactly when its rows are nonzero scalar multiples of the corresponding rows of evaluation at one common maximizing point. If all weights vanish, every observation is optimal.")),
                    Paragraph(Text("A row with nonzero offset coefficient defines its matching coordinate as u/v. Filling the other coordinates of the evaluation point preserves every old match. A row with zero offset coefficient can then gain a match at any chosen positive-weight query. That improves the weighted total strictly, with every other query bound at least as large as before."))),
                DescribeRole.Theorem)),
        []));
}
