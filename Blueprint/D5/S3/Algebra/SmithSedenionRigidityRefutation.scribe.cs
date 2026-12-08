using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class SmithSedenionRigidityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/SmithSedenionRigidityRefutation";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/smith2026catalanaveraged");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Norm equality at two leaves can hold in the real sedenions with a nonassociative generated subalgebra.",
        H("Failure of sedenion Catalan rigidity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("smith-sedenion-rigidity-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The sedenion rigidity equivalence"),
                StatementSource.FromAuthor(Disp(Equal(Named("claim"), ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Terence R. Smith, arXiv:2611.38059v1 (26 November 2026), Open Problem 7.3, asks whether the Universal Rigidity Theorem (Theorem 4.2) fails in the sixteen-dimensional sedenions. Its proposed extension quantifies over every positive leaf count N and every ordered tuple of nonzero real sedenions.")),
                    Paragraph(Text("Write S for the real sedenion space of two octonion blocks. A is the uniform Catalan average of the ordered product, over all full binary trees with N leaves, divided by the Catalan number C at N−1. Norm is the ordinary Euclidean norm of all sixteen coordinates. AssocGenerated means that the intersection of all unital real subalgebras containing the tuple is associative.")),
                    Paragraph(Text("Write f₀,…,f₇ for Smith's octonion basis e₀,…,e₇. Its positive cyclic triples are (1,2,4), (2,3,5), (3,4,6), (4,5,7), (5,6,1), (6,7,2), and (7,1,3), as in equations (3)–(4). The coordinate map sends these eight basis vectors to the D5 basis vectors indexed 0,1,2,4,3,6,7,5, with a minus sign at index 7 for f₆. Transport of D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm.mul agrees with the bilinear extension of Smith's table on all real vectors. The Cayley–Dickson multiplication on pairs is (a,b)(c,d) = (ac − conj(d)b, da + b conj(c)), extending equation (6)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("smith-sedenion-rigidity-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Norm equality does not imply associativity"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take X = (f₁, −f₂) and B = (f₃, 0). They are nonzero, and XB = (f₇, f₅). At two leaves there is precisely one ordered full binary tree, so A₂(X,B) = XB. The squared Euclidean norms of X, B, and XB are 2, 1, and 2, respectively. Thus the norm of the average equals the product of the norms.")),
                    Paragraph(Text("The generated real unital subalgebra contains X and B. The same product gives XX = (−2f₀, 0), (XX)B = (−2f₃, 0), and X(XB) = (−2f₃, −2f₆). The second blocks differ, contradicting associativity. This refutes the implication from equality to associativity and hence the proposed equivalence. Open Problem 7.3 also asks about growth and collapse rates and other tree measures, which remain separate questions."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("smith-2026-sedenion-catalan-rigidity"),
                    ResolutionKind.Refuted)))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula ClaimBody()
    {
        var n = F.Id("N");
        var x = F.Id("x");
        var i = F.Id("i");
        var fin = Call("Fin", n);
        var factor = new Formula.Apply(x, [i]);
        var nonzero = Parenthesized(Seq(Forall, Sp, i, Sp, InMacro, Sp, fin, Comma, Sp,
            factor, Sp, Neq, Sp, D(0)));
        var product = Seq(Prod, Underscore, Grp(Seq(i, Sp, InMacro, Sp, fin)), Sp,
            Call("Norm", factor));
        var equality = Equal(Call("Norm", Call("A", n, x)), product);
        return Seq(Forall, Sp, n, Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
            D(1), Sp, Le, Sp, n, Sp, Implies, Sp,
            Forall, Sp, x, Colon, Sp, fin, Sp, To, Sp, F.Id("S"), Comma, Sp,
            nonzero, Sp, Implies, Sp,
            Parenthesized(Seq(equality, Sp, Iff, Sp, Call("AssocGenerated", x))));
    }
}
