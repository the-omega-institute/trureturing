using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class PolarityAbsolutePointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints.";

    private static readonly LibraryNoteRef Dembowski =
        LibraryNoteRef.Create("D5/L/Geometry/dembowski1968finitegeometries");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number a of absolute points of a correlation of a projective plane of order n satisfies n | (a-1)^2. For a polarity it is n+1 when n is not a square, and s^2+1+2ks with 0 <= 2k <= s^2-s when n = s^2.",
        H("Absolute points of correlations and polarities of finite projective planes"),
        Blocks(
            Describe.Lean(DescribeId.Create("correlation-absolute-point-count"),
                DeclarationHandle.Create(Module + "correlation_absolute_point_count"),
                H("Absolute points of a correlation"),
                StatementSource.FromAuthor(Disp(Correlation())),
                AssessedProvenance.FromLiterature(Dembowski),
                Blocks(
                    Paragraph(Text("Let phi and psi assign a line to every point so that q lies on psi(p) whenever p lies on phi(q). Such a pair is a correlation of the plane together with its adjoint, and no symmetry is assumed. The theorem says that n divides (a-1)^2, where n is the order of the plane and a is the number of points p that lie on phi(p). If n = m*s^2 with m square-free, this means that a is 1 modulo m*s. In particular a is 1 modulo every prime divisor of n, and since n is at least 2, every correlation has an absolute point.")),
                    Paragraph(Text("Counting the pairs (p,q) with p on phi(q), and those with q on psi(p), gives the same number, so the assumed implication is an equivalence. If phi(p)=phi(q) with p and q distinct, then psi(r) is the line m joining p and q for every r on phi(p). For any point x, the lines phi(x) and phi(p) share some r, so x lies on psi(r)=m, and m would contain every point. Thus phi is injective, likewise psi, and both are bijections because a plane has as many lines as points. There is a permutation sigma of the points with psi(p)=phi(sigma(p)).")),
                    Paragraph(Text("Let A be the matrix with entry 1 at (p,q) when p lies on phi(q) and 0 otherwise. The entry of A*A at (p,q) counts the common points of psi(p) and phi(q), so it is n+1 for q=sigma(p) and 1 otherwise. Subtract from every entry of A the constant that makes the column sums zero, and call the result B. Its trace is a-n-1. Let v be an eigenvector of B for a nonzero eigenvalue x. Its entries sum to zero, so A*v = x*v and x^2*v(p) = n*v(sigma(p)). Iterating up to the order e of sigma gives x^(2e) = n^e, so x/sqrt(n) is a root of unity. Hence (a-n-1)/sqrt(n) is an algebraic integer. Its square is rational, so it is an integer, and n divides (a-n-1)^2 and therefore (a-1)^2.")),
                    Paragraph(Text("Dembowski states this congruence as equation (3) of section 3.3 and credits it to Ball (1948) and to Hoffman, Newman, Straus and Taussky (1956)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("polarity-absolute-point-count"),
                DeclarationHandle.Create(Module + "absolute_point_count"),
                H("Absolute points of a polarity"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromLiterature(Dembowski),
                Blocks(
                    Paragraph(Text("Let phi assign a line to every point so that p lies on phi(q) only if q lies on phi(p). A point is absolute when it lies on its own line. The theorem restricts the number of absolute points in terms of the order n of the plane. In particular there are at least n+1 of them and at most n*sqrt(n)+1. It does not assert that every value of k occurs.")),
                    Paragraph(Text("Symmetry makes phi injective, as for correlations, so phi is a bijection. With A as above, A*A = n*I+J and A*J = J*A = (n+1)*J, where J is the all-one matrix. With s a square root of n, adding a suitable multiple of J to A gives a matrix B with B*B = n*I. Then (I+B/s)/2 is idempotent, its trace is its rank, and the trace of A equals n+1+2ks for an integer k. The trace of A is the number a of absolute points. If n is not a square then s is irrational, which forces k=0.")),
                    Paragraph(Text("For n=s^2 it remains to bound k. The number a is not zero, since otherwise s would divide 1. On a line phi(z) that is not absolute, sending p to the common point of phi(p) and phi(z) is an involution whose fixed points are the absolute points on the line, so the number of these has the parity of n+1. An absolute line carries only one absolute point. If every point is absolute, the bound a >= n+1 is clear. Otherwise choose a point that is not absolute. For even n every line carries an absolute point, and counting along the n+1 lines through the chosen point gives a >= n+1. For odd n the n further lines through an absolute point each carry a second one, which again gives a >= n+1. Hence k >= 0.")),
                    Paragraph(Text("For the upper bound, let x(z) be the number of absolute points on phi(z). Over the n^2+n+1-a lines that are not absolute, the sum of x is a*n and the sum of its squares is a*(a+n-1). The Cauchy--Schwarz inequality gives (a-1)^2 <= n^3, that is 2k+s <= s^2.")),
                    Paragraph(Text("The form n+1+2r*sqrt(n) with r a nonnegative integer is equation (4) of section 3.3 of Dembowski, credited there to Ball (1948) and to Hoffman, Newman, Straus and Taussky (1956). The bound a >= n+1, with equality when n is not a square, is due to Baer (1946). For square n the upper bound is credited to Seib (1970). The papers of Baer, Ball, Seib, and Hoffman, Newman, Straus and Taussky were not read and are cited from later sources. Dembowski also records that a polarity of the desarguesian plane of order q has q+1 or q*sqrt(q)+1 absolute points. That sharper statement is not proved here.")),
                    Paragraph(Text("The hypotheses are needed. Every finite projective plane has a bijection from its points to its lines with no point on its own line, so symmetry cannot be dropped, and neither can the adjoint in the theorem on correlations. For the triangle, whose three lines have two points each, sending a vertex to the opposite side is symmetric without absolute points, so the defining configuration of a projective plane cannot be dropped. The real projective plane with orthogonality has a symmetric map without absolute points, so finiteness cannot be dropped. These three examples are checked in the Lean source."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Correlation()
    {
        Formula pp = F.Id("P"), ll = F.Id("L"), p = F.Id("p"), q = F.Id("q");
        Formula Phi(Formula x) => Seq(Varphi, Open, x, Close);
        Formula Psi(Formula x) => Seq(F.Psi, Open, x, Close);
        Formula count = Call("card", Seq(OpenBrace, p, Colon, pp, Mid, Sp, p, InMacro, Sp, Phi(p), CloseBrace));
        return Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, Open, pp, Sp, ll, Colon, F.Id("Type"), Close, Sp,
            OpenBracket, Call("Membership", pp, ll), CloseBracket, Sp,
            OpenBracket, Call("ProjectivePlane", pp, ll), CloseBracket, Sp,
            OpenBracket, Call("Finite", pp), CloseBracket, Sp,
            Open, Varphi, Sp, F.Psi, Colon, pp, To, Sp, ll, Close, Comma, RowBreak,
            Amp, Open, Forall, Sp, p, Sp, q, Colon, pp, Comma, Sp, p, InMacro, Sp, Phi(q), Implies, Sp,
            q, InMacro, Sp, Psi(p), Close, Implies, RowBreak,
            Amp, Call("order", pp, ll), Sp, Mid, Sp, Open, count, Minus, D(1), Close, Caret, D(2),
            End, Grp(F.Id("aligned")));
    }

    private static Formula Statement()
    {
        Formula pp = F.Id("P"), ll = F.Id("L"), p = F.Id("p"), q = F.Id("q"), s = F.Id("s"), k = F.Id("k");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula order = Call("order", pp, ll);
        Formula square = Seq(s, Caret, D(2));
        Formula Phi(Formula x) => Seq(Varphi, Open, x, Close);
        Formula count = Call("card", Seq(OpenBrace, p, Colon, pp, Mid, Sp, p, InMacro, Sp, Phi(p), CloseBrace));
        return Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, Open, pp, Sp, ll, Colon, F.Id("Type"), Close, Sp,
            OpenBracket, Call("Membership", pp, ll), CloseBracket, Sp,
            OpenBracket, Call("ProjectivePlane", pp, ll), CloseBracket, Sp,
            OpenBracket, Call("Finite", pp), CloseBracket, Sp,
            Open, Varphi, Colon, pp, To, Sp, ll, Close, Comma, RowBreak,
            Amp, Open, Forall, Sp, p, Sp, q, Colon, pp, Comma, Sp, p, InMacro, Sp, Phi(q), Implies, Sp,
            q, InMacro, Sp, Phi(p), Close, Implies, RowBreak,
            Amp, Open, Neg, Sp, Call("IsSquare", order), Implies, Sp, count, Eq, order, Plus, D(1), Close, Sp, Land, RowBreak,
            Amp, Forall, Sp, s, Colon, nat, Comma, Sp, order, Eq, square, Implies, Sp,
            Exists, Sp, k, Colon, nat, Comma, RowBreak,
            Amp, Quad, Sp, count, Eq, square, Plus, D(1), Plus, D(2), k, s, Sp, Land, Sp,
            D(2), k, Plus, s, Leq, Sp, square,
            End, Grp(F.Id("aligned")));
    }
}
