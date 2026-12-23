using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.DecisionValueScale;

internal sealed class LocalArgmaxRigidityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Linear scores are determined up to a common offset and scale by local tests at unique coordinate maxima.",
        H("Local Argmax Rigidity for Linear Scores"),
        Blocks(
            Paragraph(Text("The coordinate type I is finite, and e injects the labels into I. The coordinates outside the image of e are allowed to vary too. "
                + "Every test uses the same nonempty open scalar interval. The related global square-matrix classification is discussed by Kirscher et al., arXiv:2607.01902v2, Appendix A.2. A designated input must strictly beat every other coordinate, including coordinates without a label.")),
            Paragraph(Text("The nonempty interval makes every label testable. An empty interval makes the tests vacuous even for a negative diagonal increment. At least two labels are needed to interpret a positive increment as a nonconstant family of columns. With no labels the tests are vacuous. With a single label any increment can be absorbed into the baseline. "
                + "The injection gives different designated coordinates to different labels. If two labels share one designated coordinate, both can have the same strict input-winner test, requiring contradictory strict output inequalities.")),
            Entry("local-argmax-score", "score", "Linear score", "Sum the coordinate weights times the entries of the selected column."),
            Entry("local-argmax-winner", "Winner", "Local input test", "All weights lie in the interval, and the designated coordinate of the label is the unique maximum."),
            Entry("local-argmax-weak", "Weak", "Weak preservation", "Each tested input winner is a score maximizer."),
            Entry("local-argmax-strict", "Strict", "Strict preservation", "Each tested input winner is the unique score maximizer."),
            Entry("local-argmax-form", "Form", "Common-offset form", "Each column consists of the same baseline vector plus the shared increment at its own designated coordinate."),
            Theorem("local-argmax-difference", "score_difference", "Score differences",
                "Under the common-offset form, on every real weight vector the difference of two scores is the increment times the corresponding coordinate difference. A positive increment preserves the entire comparison and all ties.",
                "Expand each finite sum. The baseline term is common to both labels, and the remaining term is the increment times the designated coordinate."),
            Theorem("local-argmax-weak-iff", "weak_iff", "Rigidity under weak preservation",
                "Weak preservation on the given interval holds exactly for the common-offset form with a nonnegative increment.",
                "Increase either tied maximal coordinate by a positive perturbation and use the weak comparison for that winner. Taking the perturbation to zero gives equality of the two scores at the tie. Starting at a common interior value, decrease any third coordinate, or increase the two tied coordinates together. The first test gives zero on that third row of the column difference. The second gives opposite coefficients on the two designated rows. A strict input winner makes the increment nonnegative. The pairwise identities give one baseline and a single increment across all columns. Conversely the score-difference identity gives the weak comparisons."),
            Theorem("local-argmax-strict-iff", "strict_iff", "Exact strict preservation",
                "Strict preservation on the interval holds exactly for the common-offset form with a positive increment.",
                "For at least two labels, a strict comparison excludes zero scale in the weak classification. The score-difference identity then proves all strict comparisons from positive scale."),
            Theorem("local-argmax-nonconstant", "weak_nonconstant_iff", "Weak preservation with distinct columns",
                "For at least two labels, weak preservation with at least one differing entry across columns holds exactly for the common-offset form with a positive increment.",
                "In the weak classification the zero increment gives all columns equal. A positive increment changes the designated row between any two distinct labels."),
            Theorem("local-argmax-priority", "priority_iff", "Fixed least-label selection",
                "For any fixed linear order of the labels, choosing the least score maximizer gives the tested input winner exactly for the common-offset form with a positive increment.",
                "The selection criterion gives a weak maximum and excludes any smaller label with an equal score. When all columns agree, applying the criterion to tests won by two distinct labels would require each to precede the other. A positive increment makes every tested winner strict, so the same selection criterion follows."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
