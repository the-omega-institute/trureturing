using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class TwoLevelContrastRadiusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How does angular fitting error change when the separation of two target levels moves?",
        H("Moving two target levels around their midpoint"),
        Blocks(
            Paragraph(Text("At each retained address the role is zero or one. The target is the corresponding multiple of the contrast c on the unit circle. A trial t adds a free common origin to an address-dependent shape. Write E(t) for the largest retained circle distance, taking zero on an empty menu. For a new real contrast d, write U(t,d) for the same trial with its origin translated by (d−c)/2. A protocol P fixes the role table and the permitted pairs of shape and retained menu. Write H(P) if P admits a zero shape and every feasible radius at half-turn contrast is at least one quarter. Write L(P,d,r) if r is the attained least feasible radius at contrast d.")),
            Describe.Lean(DescribeId.Create("two-level-contrast-radius"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius"),
                H("Half the contrast displacement suffices"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("t"), Comma, F.Id("d"), Comma, Sp, F.Id("E"), Open, F.Id("U"), Open,
                    F.Id("t"), Comma, F.Id("d"), Close, Close, Sp, Le, Sp, F.Id("E"), Open, F.Id("t"), Close, Sp, Plus, Sp,
                    Lvert, Sp, F.Id("d"), Minus, F.Id("c"), Rvert, F.Slash, D(2), Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("P"), Comma, Sp, F.Id("H"), Open, F.Id("P"), Close, Sp, Land, Sp,
                    D(0), Sp, Le, Sp, F.Id("d"), Sp, Le, Sp, D(1), F.Slash, D(2), Sp, Implies, Sp,
                    F.Id("L"), Open, F.Id("P"), Comma, F.Id("d"), Comma, F.Id("d"), F.Slash, D(2), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("After the common half-shift, a zero-role target moves relative to the prediction by half the contrast change. A one-role target moves by the same amount with the opposite sign. The circle distance is bounded by the absolute real displacement, even when the chosen lifts cross the circle seam. The triangle inequality and a maximum over the same retained menu give the first bound.")),
                    Paragraph(Text("To fit contrast d between zero and half a turn, use an allowed zero shape with origin d/2. Its two target errors are bounded by d/2. Conversely, move any fit at d to half-turn contrast. If its original radius is e, the antipodal obstruction gives one quarter at most e+(1/2−d)/2. Rearrangement forces e to be at least d/2. The witnessed constant fit establishes attainment for arbitrary allowed families of shapes and masks.")),
                    Paragraph(Text("For two independent reports with the same angular error bound, a discrepancy between their predictions can be hidden if their error arcs meet. In a model to which the antipodal quarter-turn discrepancy obstruction applies, the critical single-report half-width is then d/4. The protocol supplies its separate antipodal hypothesis."))),
                DescribeRole.Theorem))));
}
