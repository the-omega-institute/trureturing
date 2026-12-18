using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.FuzzyMetric;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "George–Veeramani fuzzy metrics",
        H("George–Veeramani fuzzy metrics"),
        Blocks(
            Paragraph(Text("A continuous t-norm is a continuous, associative, commutative, "
                + "coordinatewise nondecreasing operation on the closed unit interval with neutral "
                + "element one. Product is ordinary multiplication. Łukasiewicz takes the maximum "
                + "of zero and the sum of the inputs minus one.")),
            Paragraph(Text("A George–Veeramani fuzzy metric has nonempty carrier and values in "
                + "(0,1] at positive real times. It is symmetric, takes value one exactly on the "
                + "diagonal, is continuous in positive time and satisfies the triangle inequality "
                + "with output time t+s. Strongness uses one common time in all three terms.")),
            Paragraph(Text("An admissible control is continuous and nondecreasing on (0,1], maps "
                + "that interval into itself, and lies strictly above the identity on (0,1). "
                + "Strict fuzzy contractivity requires the similarity after shifting both indices "
                + "to be at least the control applied to the original similarity, at every pair of "
                + "indices and every positive real time. A Cauchy sequence has, for every positive "
                + "time and every epsilon in (0,1), a tail on which every pair has similarity "
                + "strictly greater than one minus epsilon.")))));
}
