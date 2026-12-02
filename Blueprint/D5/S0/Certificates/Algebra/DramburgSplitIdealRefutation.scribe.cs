using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Algebra;

internal sealed class DramburgSplitIdealRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HomologicalAlgebra/dramburg2026isomorphisms");

    private static readonly Formula K = F.Id("k");
    private static readonly Formula A = F.Id("A");
    private static readonly Formula G = F.Id("g");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula J = F.Id("J");
    private static readonly Formula AZero = Piece(Num(0));
    private static readonly Formula AOne = Piece(Num(1));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A dual-number product refutes the splitting assertion in Dramburg Question 6.1.",
        H("Scalar codimension and split ideals"),
        Blocks(
            Describe.Lean(DescribeId.Create("split-ideal-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Dramburg Question 6.1"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Dramburg, arXiv:2609.03288v1, §6, Question 6.1, printed page 9.")),
                    Paragraph(Text(
                        "“Let A• be standard graded, locally finite and semiconnected. Let "
                        + "J ⊴ be an ideal with dim(A/J) = dim(A₀). Is J necessarily split?”")),
                    Paragraph(Text(
                        "The Library note records the omitted ambient algebra after ⊴ and the "
                        + "reading J ⊴ A from Definition 4.1. The formal claim takes k and A in "
                        + "Type 0. The graded submodules g form an internal integer grading of "
                        + "the k-algebra A. Vanishing negative grades and semisimplicity of g(0) "
                        + "give semiconnectedness. The adjoin condition gives standard generation "
                        + "and module finiteness gives local finiteness. The dimension is scalar rank "
                        + "over k. J ranges over two-sided ideals, and the map in the conclusion "
                        + "is the degree-zero inclusion followed by the canonical quotient map. "
                        + "Its bijectivity is the isomorphism condition in Definition 4.1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("split-ideal-refutation"),
                DeclarationHandle.Create(Prefix + "result"), H("The splitting assertion is false"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Parenthesized(ClaimFormula())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Over any field k, take the product of the dual numbers over k with k. "
                        + "In degree zero take the scalar copy of k in the dual numbers and the last "
                        + "factor k. In degree one take the epsilon line in the first factor. "
                        + "All other grades are zero. The constant and epsilon parts decompose every "
                        + "element uniquely, the epsilon line has square zero, and multiplication by "
                        + "degree zero preserves that line. The two pieces generate the algebra. "
                        + "Both pieces are finite-dimensional and the degree-zero algebra is a "
                        + "product of fields.")),
                    Paragraph(Text(
                        "Take the kernel of the first projection as J. The actual ideal quotient is "
                        + "isomorphic to the dual numbers by the first isomorphism theorem. "
                        + "The quotient and degree-zero algebra each have dimension two over k. "
                        + "The element (0, 1) lies in degree zero, is a nonzero idempotent, and maps "
                        + "to zero in the quotient. Thus the canonical composite fails injectivity. "
                        + "Taking k to be the rationals gives the Type 0 counterexample to the "
                        + "published universal assertion."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dramburg-2026-question-6-1-split-ideals"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var carrierType = Seq(Name("Type"), Sp, Num(0));
        var ints = Seq(Mathbb, Grp(F.Id("Z")));
        var grading = Seq(ints, Sp, To, Sp, Call("Submodule", K, A));
        var nonnegative = Parenthesized(Seq(Forall, Sp, I, Sp, Lt, Sp, Num(0), Comma, Sp,
            Equal(Piece(I), Perp)));
        var generators = Parenthesized(Seq(AZero, Sp, Cup, Sp, AOne));
        var standard = Equal(Call("adjoin", K, generators), Name("top"));
        var locallyFinite = Parenthesized(Seq(Forall, Sp, I, Comma, Sp, Call("ModuleFinite", K, Piece(I))));
        var quotient = Parenthesized(Seq(A, Slash, J));
        var dimension = Equal(Call("rank", K, quotient), Call("rank", K, AZero));
        var inclusion = new Formula.Subscript(Name("val"), G);
        var projection = new Formula.Subscript(Name("mk"), J);
        var composite = Parenthesized(Seq(projection, Sp, Circ, Sp, inclusion));

        return Seq(Forall, Sp, Binder(K, carrierType), Sp, Binder(A, carrierType), Sp,
            Instance("Field", K), Sp, Instance("Ring", A), Sp, Instance("Algebra", K, A), Sp,
            Binder(G, grading), Sp, Instance("GradedAlgebra", G), Comma, Sp,
            nonnegative, Sp, To, Sp, Call("IsSemisimpleRing", AZero), Sp, To, Sp,
            standard, Sp, To, Sp, locallyFinite, Sp, To, Sp,
            Forall, Sp, Binder(J, Call("Ideal", A)), Sp, Instance("IsTwoSided", J), Comma, Sp,
            dimension, Sp, To, Sp, Call("Bijective", composite));
    }

    private static Formula Piece(Formula index) => new Formula.Apply(G, [index]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula Binder(Formula variable, Formula type) =>
        Parenthesized(Seq(variable, Colon, Sp, type));
    private static Formula Instance(string name, params Formula[] args) =>
        Seq(OpenBracket, Call(name, args), CloseBracket);
}
