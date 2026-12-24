using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class OrderedNullPolynomialRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/OrderedNullPolynomialRefutation";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/almaktrygunay2026triangular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered scalar null polynomials can fail ideal closure in three variables over the two-element field.",
        H("Ordered scalar null polynomials need not form an ideal"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ordered-null-polynomial-question"),
                DeclarationHandle.Create(Module + ".Question58"),
                H("Al-Maktry–Günay Question 5.8"),
                StatementSource.FromAuthor(Disp(Equal(Named("Question58"), ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Convention 5.1 evaluates a commutative monomial by multiplying the substituted powers in increasing variable index, with the image of its scalar coefficient on the left. The Lean index 0 corresponds to the paper’s first variable. Definition 5.6 requires vanishing on every tuple in the algebra.")),
                    Paragraph(Text("For every natural number k at least three, every commutative ring R, and every associative unital noncommutative R-algebra A with central scalars, the proposed ideal property says that the set of scalar null polynomials equals the carrier of an ideal in the commutative polynomial ring in k variables."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ordered-null-polynomial-refutation"),
                DeclarationHandle.Create(Module + ".result"),
                H("A null polynomial whose middle-variable multiple is non-null"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Work over the two-element field and use three variables. The algebra has two vertices, a loop u at vertex 0, an arrow a from 0 to 1, and an arrow b back to 0. Its 43 coordinates are the two vertices, the distinct proper positive-length factors of uuabuuab and uabababu, and a single top coordinate for the two full paths.")),
                    Paragraph(Text("Multiplication sums coefficient products over the cuts of each path. The top coordinate uses the interior cuts of both words and one cut at each endpoint. Finite checks establish the associativity and unit laws on the cut lists, and the coefficient identities extend those laws to all algebra elements. The vertex-0 idempotent and the arrow a witness noncommutativity.")),
                    Paragraph(Text("Put p(T) = (T² + T)⁴ and F = p(x₁)p(x₃). For arbitrary s, the vertex coordinates of s² + s vanish, so p(s) starts in degree four. In p(s)p(t) the only possible contributions are the top cuts uuab | uuab and uaba | babu. Each half contributes the product of the three degree-one arrow coefficients of the corresponding quadratic. Repetition of an arrow leaves its coefficient unchanged over the two-element field. The two contributions cancel for every s and t, so F vanishes on every tuple.")),
                    Paragraph(Text("Ordered evaluation of x₂F at (s, e₀, s) is p(s)e₀p(s). With s = u + a + b, insertion of the vertex-0 idempotent keeps the first cut and deletes the second, leaving the nonzero top basis vector. Closure under multiplication by x₂ therefore fails."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("al-maktry-gunay-2026-question-5-8"),
                    ResolutionKind.Refuted)))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula ClaimBody()
    {
        var k = F.Id("k");
        var r = F.Id("R");
        var a = F.Id("A");
        return Seq(Forall, Sp, k, Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
            Forall, Sp, r, Comma, Sp, a, Comma, Sp,
            Parenthesized(Seq(D(3), Sp, Le, Sp, k, Sp, Land, Sp,
                Call("CommRing", r), Sp, Land, Sp, Call("NoncommAlg", r, a))),
            Sp, Implies, Sp, Call("IsIdeal", Call("Null", r, k, a)));
    }
}
