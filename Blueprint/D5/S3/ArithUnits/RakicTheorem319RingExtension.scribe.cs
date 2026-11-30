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
    private static readonly Formula U = F.Id("u");
    private static readonly Formula V = F.Id("v");
    private static readonly Formula RightFactor = F.Id("r");
    private static readonly Formula LeftFactor = F.Id("l");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The necessity implication of Rakić's singleton g-plus transitivity criterion fails over unital associative rings.",
        H("Transitivity of a singleton g-plus relation"),
        Blocks(
            Definition("SpaceLE", H("The space preorder"), Binder(Seq(X, Sp, Y), R),
                Apply("SpaceLE", X, Y),
                Conjoin(Paren(Quantify(Exists, RightFactor, Equal(X, Product(Y, RightFactor)))),
                    Paren(Quantify(Exists, LeftFactor, Equal(X, Product(LeftFactor, Y))))),
                "The ring space preorder requires membership in both principal ideals yR and Ry."),
            Definition("ReflexiveSelection", H("Reflexive inverse selection"), SelectionBinder(),
                Apply("ReflexiveSelection", G),
                Quantify(Forall, Seq(X, Sp, U), Seq(Selected(X, U), Sp, To, Sp,
                    Conjoin(Equal(Product(X, U, X), X), Equal(Product(U, X, U), U)))),
                "An optional value at x is a single inverse satisfying both reflexive inverse identities."),
            Definition("Supported", H("Support of the selection"), Seq(SelectionBinder(), Sp, Binder(X, R)),
                Apply("Supported", G, X), Quantify(Exists, U, Selected(X, U)),
                "The support consists of the elements with a selected value."),
            Definition("Plus", H("The g-plus relation"), Seq(SelectionBinder(), Sp, Binder(Seq(X, Sp, Y), R)),
                Apply("Plus", G, X, Y), Conjoin(Apply("SpaceLE", X, Y),
                    Paren(Quantify(Exists, U, Conjoin(Selected(X, U), Equal(X, Product(X, U, Y, U, X)))))),
                "The sandwich equation is the one in Definition 3.7. For a reflexive selection "
                + "it is equivalent to uyu = u for the selected value u."),
            Definition("StrongPlus", H("The strong g-plus relation"),
                Seq(SelectionBinder(), Sp, Binder(Seq(X, Sp, Y), R)),
                Apply("StrongPlus", G, X, Y), Conjoin(Apply("SpaceLE", X, Y),
                    Paren(Quantify(Exists, Seq(U, Sp, V), Conjoin(Selected(X, U),
                        Conjoin(Selected(Y, V), Apply("MinusOrder", U, V)))))),
                "The selected inverses are compared by the two-sided minus order. Some h must "
                + "satisfy uhu = u, hu = hv and uh = vh."),
            Describe.Lean(DescribeId.Create("necessity-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Necessity implication over rings"),
                StatementSource.FromAuthor(Disp(NecessityFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Theorem 3.19 concerns full complex matrix spaces. Section 4 asks which results "
                        + "extend to rings. The ring claim is the necessity implication of (3.4) with "
                        + "the space preorder defined by the two principal ideals.")),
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

    private static DocumentBlock Definition(string name, Heading title, Formula parameters,
        Formula application, Formula body, string prose) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            title, StatementSource.FromAuthor(Disp(Seq(
                RingBinders(Seq(Name("Type"), Star)), Sp, parameters, Comma, Sp,
                application, Sp, Iff, Sp, Paren(body)))),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula NecessityFormula()
    {
        var transitive = Paren(Seq(Forall, Sp, Binder(Seq(X, Sp, Y, Sp, Z), R), Comma, Sp,
            Apply("Plus", G, X, Y), Sp, To, Sp, Apply("Plus", G, Y, Z), Sp, To, Sp,
            Apply("Plus", G, X, Z)));
        var nonmaximal = Paren(Seq(Exists, Sp, Binder(Z, R), Comma, Sp,
            Z, Sp, Neq, Sp, B, Sp, Land, Sp, Apply("Plus", G, B, Z)));
        return Seq(RingBinders(Name("Type")), Sp, SelectionBinder(), Comma, Sp,
            Apply("ReflexiveSelection", G), Sp, To, Sp,
            transitive, Sp, To, Sp,
            Forall, Sp, Binder(Seq(A, Sp, B), R), Comma, Sp,
            Apply("Supported", G, A), Sp, To, Sp, Apply("Supported", G, B), Sp, To, Sp,
            Apply("Plus", G, A, B), Sp, To, Sp, nonmaximal, Sp, To, Sp,
            Apply("StrongPlus", G, A, B));
    }

    private static Formula RingBinders(Formula universe) =>
        Seq(Forall, Sp, Binder(R, universe), Sp, OpenBracket, Apply("Ring", R), CloseBracket);
    private static Formula SelectionBinder() => Binder(G, Seq(R, Sp, To, Sp, Apply("Option", R)));
    private static Formula Quantify(Formula quantifier, Formula variables, Formula body) =>
        Seq(quantifier, Sp, Binder(variables, R), Comma, Sp, body);
    private static Formula Selected(Formula element, Formula inverse) =>
        Equal(new Formula.Apply(G, [element]), Apply("some", inverse));
    private static Formula Equal(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);
    private static Formula Conjoin(Formula left, Formula right) => Seq(left, Sp, Land, Sp, right);
    private static Formula Product(params Formula[] factors) =>
        Seq([.. factors.SelectMany((factor, index) => index == 0 ? new[] { factor } : [Sp, Cdot, Sp, factor])]);

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Binder(Formula name, Formula type) => Paren(Seq(name, Colon, Sp, type));
}
