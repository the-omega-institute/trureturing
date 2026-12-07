using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.Galois;

internal sealed class FrobeniusCompanionDescentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Factorization/Galois/FrobeniusCompanionDescent.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic companion products and an affine lift for the sparse S3 coefficient equation.",
        H("Frobenius companion descent"),
        Blocks(
            Paragraph(Text("Let K be a field, tau a field automorphism, M a two by two matrix and u a two-coordinate vector. Set S(v)=tau inverse applied coordinatewise to Mv+u. No invertibility of M is assumed. The forward recurrences start at P_0=I and q_0=0, with P_(i+1)=tau^i(M)P_i and q_(i+1)=tau^i(M)q_i+tau^i(u). Matrix twisting is entrywise; the multiplication order is part of the construction.")),
            Paragraph(Text("McGuire and Sheekey give the homogeneous companion product and root counts in arXiv:1806.05853, sections 2.3 and 3.3. The column convention transposes their homogeneous product. The affine forcing and explicit lift are derived here.")),
            Entry("iterate_eq_inverse_twist", "Forward cyclic companion induction",
                Seq(Pow(I("S"), I("i")), Open, I("v"), Close, Eq,
                    Pow(I("tau"), Seq(Minus, I("i"))), Open,
                    Sub(I("P"), I("i")), I("v"), Plus, Sub(I("q"), I("i")), Close),
                "The proof inducts on i and applies tau^i to the actual semilinear iterate. It gives S^i(v)=tau^(-i)(P_i v+q_i), rather than assuming a monodromy formula. The new twisted matrix multiplies the previous product on the left."),
            Entry("periodic_iff_linear_system", "The full-period ordinary system",
                Seq(Pow(I("tau"), I("n")), Eq, D(1), Rightarrow, Sp,
                    Open, Pow(I("S"), I("n")), Open, I("v"), Close, Eq, I("v"), Iff, Sp,
                    Open, I("I"), Minus, Sub(I("P"), I("n")), Close, I("v"), Eq,
                    Sub(I("q"), I("n")), Close),
                "If tau^n is the identity, the periodic locus is exactly the solution set of (I-P_n)v=q_n over K. This is an ordinary system with two coordinates, including singular and inconsistent cases."),
            Paragraph(Text("For the affine lift assume explicitly that n is nonzero in K, equivalently that the field characteristic does not divide n. Define a(v)=n^(-1) times the sum of S^i(v) for 0<=i<n. This is the trace-one special case alpha=1/n. A trace-one lift in characteristic dividing n is outside this formal result.")),
            Entry("step_orbit_average", "Every periodic state has a fixed affine average",
                Seq(I("n"), Neq, Sp, D(0), Land, Sp, Pow(I("S"), I("n")), Open, I("v"), Close,
                    Eq, I("v"), Rightarrow, Sp, I("S"), Open, I("a"), Open, I("v"), Close,
                    Close, Eq, I("a"), Open, I("v"), Close),
                "The orbit sum shifts by one place because S^n(v)=v. The average weights sum to one and 1/n is fixed by every field automorphism, so the affine forcing is preserved. This proof works even for singular M and does not require tau itself to have period n."),
            Paragraph(Text("For W x+A tau(x)+B tau(tau(x))=t with B nonzero, choose M with rows (0,1) and (-W/B,-A/B), and u=(0,t/B). The negative signs disappear in characteristic two. There is no nonvanishing premise on W or A.")),
            Entry("companion_fixed_iff", "Fixed companion states identify scalar roots",
                Seq(I("B"), Neq, Sp, D(0), Rightarrow, Sp, Open, I("S"), Open, I("v"), Close,
                    Eq, I("v"), Iff, Sp, Sub(I("v"), D(1)), Eq, I("tau"), Open,
                    Sub(I("v"), D(0)), Close, Land, Sp, Scalar(Sub(I("v"), D(0))), Close),
                "The first coordinate equation forces v_1=tau(v_0), and the second is exactly the original scalar equation after multiplying by B. Every scalar root therefore supplies its unique companion fixed state (x,tau(x))."),
            Entry("companion_average_solves", "The explicit scalar lift from every ordinary solution",
                Seq(I("B"), Neq, Sp, D(0), Land, Sp, Pow(I("tau"), I("n")), Eq, D(1), Land, Sp,
                    I("n"), Neq, Sp, D(0), Land, Sp, Open, I("I"), Minus, Sub(I("P"), I("n")), Close,
                    I("v"), Eq, Sub(I("q"), I("n")), Rightarrow, Sp,
                    Sub(I("a"), D(1)), Eq, I("tau"), Open, Sub(I("a"), D(0)), Close,
                    Land, Sp, Scalar(Sub(I("a"), D(0)))),
                "Here a=a(v) is the displayed orbit average. For each v solving the ordinary system, its average has consecutive conjugate coordinates and its first coordinate is a scalar root. This theorem is used in the reverse implication of the solvability equivalence."),
            Entry("scalar_solvable_iff_linear_system", "Scalar solvability equals consistency of the two-coordinate system",
                Seq(I("B"), Neq, Sp, D(0), Land, Sp, Pow(I("tau"), I("n")), Eq, D(1), Land, Sp,
                    I("n"), Neq, Sp, D(0), Rightarrow, Sp, Open,
                    Open, Exists, Sp, I("x"), Comma, Scalar(I("x")), Close, Iff, Sp,
                    Open, Exists, Sp, I("v"), Comma, Open, I("I"), Minus, Sub(I("P"), I("n")),
                    Close, I("v"), Eq, Sub(I("q"), I("n")), Close, Close),
                "A scalar root gives a fixed and hence periodic companion state. Conversely average any solution of the full-period ordinary system and take its first coordinate. The preceding theorems provide the explicit lift, rather than a criterion whose affine compatibility is assumed."),
            Paragraph(Text("In the normalized six-term support S3={0,1,2,3,5,8} for the Castello et al. arXiv:2501.03802v1 section 9(2) search, take K=GF(4^17), tau=sigma^3, x=c_3, W=b_9+d_6 d_9, A=d_1 d_9, B=d_1 d_4+b_4 and t=d_1+d_9. Subscripts denote sigma conjugates. Either Frobenius direction has period 17. Since K has characteristic two, 17 equals one in K and the average is the unscaled orbit sum. Thus the nonzero-period premise preserves the intended application. The B=0 branch is not part of this two-coordinate theorem.")),
            Paragraph(Text("This formalizes the companion reduction and affine lift used by the exact support census; it does not formalize the numerical census or settle the paper's overall open problem. The separate computation excludes distance twelve for this support and its reflection. Homogeneous invariant bases and dimension descent are already available in GaloisVectorDescent.exists_invariant_basis and GaloisVectorDescent.descentEquiv; those general results are not reproved or claimed as new here. Root counting and characteristic-dividing-period trace-one weights are not conclusions of this module.")))));

    private static DocumentBlock.Describe Entry(string name, string title, Formula statement, string proof) =>
        Describe.Lean(DescribeId.Create("frobenius-companion-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula Scalar(Formula x) => Seq(I("W"), x, Plus, I("A"), I("tau"), Open,
        x, Close, Plus, I("B"), I("tau"), Open, I("tau"), Open, x, Close, Close, Eq, I("t"));
    private static Formula I(string s) => F.Id(s);
    private static Formula Pow(Formula a, Formula b) => Seq(a, Caret, Grp(b));
    private static Formula Sub(Formula a, Formula b) => Seq(a, Underscore, Grp(b));
}
