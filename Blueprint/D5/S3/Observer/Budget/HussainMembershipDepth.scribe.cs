using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Budget;

internal sealed class HussainMembershipDepthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Budget/HussainMembershipDepth.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Computability/hussain2026decisiontrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite binary language has deterministic membership depth four and arbitrary membership depth two.",
        H("Hussain Question 4 on membership depth"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hussain-membership-depth-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Universal equality of the two membership depths"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    Operator("claim"), FormulaLogicOperator.Iff, GroupedClaim()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Question 4 in §6 concerns both membership depths from §2, Definitions 3–5 and 7–8. "
                        + "Every word of length n must have a compatible complete path, and every compatible complete path "
                        + "must return its membership label. The bound covers all complete paths and counts query nodes. "
                        + "A constant false leaf gives depth zero when the member slice is empty.")),
                    Paragraph(Text("A deterministic tree has one unlabeled edge out of the root and distinct letter "
                        + "branches at each query node. An arbitrary tree may have several unlabeled root edges and "
                        + "several branches carrying the same letter at a query. Its minimum depth is the maximum "
                        + "minimum certificate size over the entire finite input domain, as in Proposition 1. "
                        + "A complete path yields a certificate by taking its distinct queried positions. Conversely, "
                        + "one root branch per input can query that input’s certificate and return its label."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hussain-membership-depth-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The two membership depths differ"),
                StatementSource.FromAuthor(Disp(Seq(Neg, GroupedClaim()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take the scattered-subword closure of the binary words of length four "
                        + "with two ones in the first pair or two ones in the second pair. The language is finite. "
                        + "A scattered subword of the same length as its generator equals that generator, so membership "
                        + "on the four-letter slice is exactly the disjunction of those two conditions.")),
                    Paragraph(Text("To certify acceptance, show two ones in one pair. To certify rejection, "
                        + "show a zero in each pair. For the all-ones word, a singleton coordinate can also agree "
                        + "with a rejected word that has a one only at that coordinate. Thus the arbitrary depth is two.")),
                    Paragraph(Text("Against a deterministic tree, answer one on the first distinct coordinate queried "
                        + "in each pair and zero on the second, keeping repeated replies consistent. Until all four "
                        + "coordinates have been queried, the replies admit both an accepted and a rejected completion. "
                        + "Reading all four coordinates attains the lower bound."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hussain-2026-membership-depth-question-4"),
                    ResolutionKind.Refuted)))));

    private static Formula GroupedClaim()
    {
        Formula alphabet = F.Id("A"), language = F.Id("L"), length = F.Id("n");
        return Seq(Left, Open, new Formula.Aligned([
            Seq(Amp, Forall, Sp, Typed("A", Operator("Type")), Sp,
                OpenBracket, Call("Fintype", alphabet), CloseBracket, Comma, Quad,
                Le(D(2), Apply(Seq(Operatorname, Grp(F.Id("Fintype"), Dot, F.Id("card"))), alphabet)),
                Sp, Longrightarrow),
            Seq(Amp, Forall, Sp, Typed("L", Call("Set", Call("List", alphabet))), Sp,
                Typed("n", Seq(Mathbb, Grp(F.Id("N")))), Comma, Quad, Le(D(1), length),
                Sp, Longrightarrow, Sp, Call("SubwordClosed", language), Sp, Longrightarrow),
            Seq(Amp, Equal(Call("deterministicMembershipDepth", language, length),
                Call("arbitraryMembershipDepth", language, length)))
        ]), Right, Close);
    }

    private static Formula Typed(string name, Formula type) =>
        Seq(Open, F.Id(name), Colon, Sp, type, Close);

    private static Formula Operator(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] args) => Apply(Operator(name), args);

    private static Formula Apply(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
