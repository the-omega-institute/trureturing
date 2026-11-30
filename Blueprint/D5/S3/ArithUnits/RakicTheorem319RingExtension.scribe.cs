using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class RakicTheorem319RingExtensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithUnits/RakicTheorem319RingExtension.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/ArithUnits/rakic2026squareanalogue");

    private static readonly Formula R = F.Id("R");
    private static readonly Formula G = F.Id("g");
    private static readonly Formula A = F.Id("a");
    private static readonly Formula B = F.Id("b");
    private static readonly Formula X = F.Id("x");
    private static readonly Formula Y = F.Id("y");
    private static readonly Formula Z = F.Id("z");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The necessity implication of Rakić's singleton g-plus transitivity criterion fails over unital associative rings.",
        H("Transitivity of a singleton g-plus relation"),
        Blocks(
            Describe.Lean(DescribeId.Create("necessity-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Necessity implication over rings"),
                StatementSource.FromAuthor(Disp(NecessityFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The space preorder on a unital associative ring compares x to y when x belongs "
                        + "to both yR and Ry. A reflexive selection g has at most one value at each x. "
                        + "Supported elements have a value u with xux = x and uxu = u. "
                        + "An empty value is allowed at any element.")),
                    Paragraph(Text(
                        "Plus(g,x,y) requires the space comparison and a selected u at x with uyu = u. "
                        + "For a reflexive inverse u this is equivalent to x = xuyux, the equation "
                        + "in Definition 3.7. StrongPlus(g,x,y) requires the space comparison and selected "
                        + "values u and v at x and y with u below v in the minus order. "
                        + "This means that some h satisfies uhu = u, hu = hv and uh = vh.")),
                    Paragraph(Text(
                        "Transitivity quantifies over all triples of ring elements. "
                        + "The distinct successor z ranges over the whole ring. "
                        + "The conclusion in (3.4) concerns supported a and b."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("necessity-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("Upper triangular counterexample"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Paren(NecessityFormula())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the ring of upper triangular 3 by 3 matrices over the field with two "
                        + "elements. Put a = diag(1,0,0), b = diag(1,1,0) and c = b + E13, where E13 "
                        + "has its only nonzero entry in row 1, column 3. Select the inverses 0, a "
                        + "and c at 0, a and b respectively, and the ordinary inverse at every unit. "
                        + "The selection is empty elsewhere.")),
                    Paragraph(Text(
                        "Zero compares to every element. A comparison whose first element is a unit "
                        + "forces equality. In a chain with first element b, the space comparison "
                        + "excludes 0 and a as middle elements. The remaining nontrivial case is a "
                        + "below b below z. Then czc = c gives z11 = 1, so aza = a, and the two "
                        + "principal ideal comparisons compose.")),
                    Paragraph(Text(
                        "The plus comparisons a below b and b below 1 hold, and b differs from 1. "
                        + "A minus-order comparison of a to c would require aha = a and ha = hc. "
                        + "The first equation forces h11 = 1, while the second equates the (1,3) "
                        + "entries 0 and 1."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("rakic-2026-theorem-3-19-ring-extension"),
                    ResolutionKind.Refuted)))));

    private static Formula NecessityFormula()
    {
        var transitive = Paren(Seq(Forall, Sp, Binder(Seq(X, Sp, Y, Sp, Z), R), Comma, Sp,
            Apply("Plus", G, X, Y), Sp, To, Sp, Apply("Plus", G, Y, Z), Sp, To, Sp,
            Apply("Plus", G, X, Z)));
        var nonmaximal = Paren(Seq(Exists, Sp, Binder(Z, R), Comma, Sp,
            Z, Sp, Neq, Sp, B, Sp, Land, Sp, Apply("Plus", G, B, Z)));
        return Seq(Forall, Sp, Binder(R, Name("Type")), Sp, OpenBracket, Apply("Ring", R), CloseBracket,
            Sp, Binder(G, Seq(R, Sp, To, Sp, Apply("Option", R))), Comma, Sp,
            Apply("ReflexiveSelection", G), Sp, To, Sp,
            transitive, Sp, To, Sp,
            Forall, Sp, Binder(Seq(A, Sp, B), R), Comma, Sp,
            Apply("Supported", G, A), Sp, To, Sp, Apply("Supported", G, B), Sp, To, Sp,
            Apply("Plus", G, A, B), Sp, To, Sp, nonmaximal, Sp, To, Sp,
            Apply("StrongPlus", G, A, B));
    }

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Binder(Formula name, Formula type) => Paren(Seq(name, Colon, Sp, type));
}
