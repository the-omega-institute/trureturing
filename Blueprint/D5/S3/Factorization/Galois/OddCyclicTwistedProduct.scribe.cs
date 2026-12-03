using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.Galois;

internal sealed class OddCyclicTwistedProductDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Factorization/Galois/OddCyclicTwistedProduct.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact norm-square obstruction and fixed-involution kernel for an odd cyclic action.",
        H("Odd cyclic twisted products"),
        Blocks(
            Paragraph(Text("Let G be an arbitrary commutative group, tau a multiplicative automorphism and m a natural number. Assume tau^(2m+1)=1; this is a period, not necessarily the exact order. Write N(w)=product tau^i(w) for 0<=i<2m+1 and O(w)=product tau^(2i+1)(w) for 0<=i<m. In Lean, N is orbitNorm tau (2*m+1) and O is oddProduct tau m. No finiteness, field structure or unique square roots are assumed.")),
            Paragraph(Text("Pair the successive indices (1,2), (3,4), ..., (2m-1,2m). Multiplicativity gives O(w) tau(O(w)) w=N(w), including m=0. Shifting the full product by one index and using the period shows tau(N(w))=N(w). Also N(d tau(d))=N(d) tau(N(d))=N(d)^2. These identities supply the construction and the only obstruction.")),
            Entry("explicit_preimage", "A constructive preimage",
                Seq(Open, T(I("r")), Eq, I("r"), Land, Sp,
                    Pow(I("r"), D(2)), Eq, N(I("w")), Close, Rightarrow, Sp,
                    Preimage(), Cdot, Sp, T(Preimage()), Eq, I("w")),
                "If r is fixed and r^2=N(w), set d=r/O(w). Then d tau(d)=r^2/(O(w) tau(O(w)))=w by the pairing identity. This construction itself does not require the period hypothesis."),
            Entry("exists_twisted_product_iff", "The exact image criterion",
                Seq(Period(), Rightarrow, Sp, Open,
                    Open, Exists, Sp, I("d"), Comma, Twisted(I("d")), Eq, I("w"), Close,
                    Iff, Sp, Open, Exists, Sp, I("r"), Comma, T(I("r")), Eq, I("r"),
                    Land, Sp, Pow(I("r"), D(2)), Eq, N(I("w")), Close, Close),
                "Necessity takes r=N(d): the period makes this root fixed and the norm of d tau(d) is its square. Sufficiency uses the displayed quotient r/O(w). A square root in the fixed subgroup is the precise obstruction; neither odd period alone nor a root with no fixedness justification is asserted to suffice here."),
            Entry("twisted_product_eq_one_iff", "The exact kernel",
                Seq(Period(), Rightarrow, Sp, Open, Twisted(I("d")), Eq, D(1), Iff, Sp,
                    Open, T(I("d")), Eq, I("d"), Land, Sp, Pow(I("d"), D(2)), Eq, D(1), Close, Close),
                "When d tau(d)=1, multiplicativity gives O(d) tau(O(d))=1. Pairing therefore gives N(d)=d, so invariance of the norm makes d fixed. The original equation then says d^2=1. Conversely a fixed element with square one is in the kernel. Thus the kernel consists exactly of the fixed elements of order dividing two, including the identity."),
            Entry("bijective_twisted_product_of_bijective_square", "Bijectivity from bijective squaring",
                Seq(Open, Period(), Land, Sp, Bijective(Seq(I("x"), Mapsto, Sp, Pow(I("x"), D(2)))), Close,
                    Rightarrow, Sp, Bijective(Seq(I("d"), Mapsto, Sp, Twisted(I("d"))))),
                "Surjective squaring supplies a root of N(w), and injective squaring forces that root to be fixed, since tau(r)^2=tau(N(w))=N(w)=r^2. For injectivity, the quotient of two preimages lies in the kernel, and injective squaring makes every element with square one equal to one. The group need not be finite."),
            Paragraph(Text("Application to the Castello et al. arXiv:2501.03802v1 section 9(2) six-term-support search: take the multiplicative group of K=GF(4^17), sigma the 4-power Frobenius or its inverse, and tau=sigma^3. Then tau^17=1, so m=8 applies. Squaring in this finite characteristic-two field is bijective, hence d maps to w=d sigma^3(d) bijectively on nonzero elements; extending by zero gives a bijection on K. With d_i=sigma^i(d), this justifies w_i=d_i d_(i+3). The same reasoning applies to the stable binary subfield GF(2^17). This is the group-theoretic change of variable used in the coefficient elimination, not a proof of the remaining Ore remainder equations, exact support, candidate counts or existence of a split polynomial. FrobeniusAffineTraceDescent treats the separate affine companion consistency step. No novelty claim is made for the underlying cyclic norm mechanism.")))));

    private static DocumentBlock.Describe Entry(string name, string title, Formula statement, string proof) =>
        Describe.Lean(DescribeId.Create("odd-cyclic-twisted-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula I(string s) => F.Id(s);
    private static Formula Pow(Formula a, Formula b) => Seq(a, Caret, Grp(b));
    private static Formula T(Formula x) => Seq(F.Tau, Open, x, Close);
    private static Formula N(Formula x) => Seq(I("N"), Open, x, Close);
    private static Formula Twisted(Formula x) => Seq(x, Cdot, Sp, T(x));
    private static Formula Preimage() => new Formula.Fraction(I("r"), Seq(I("O"), Open, I("w"), Close));
    private static Formula Period() => Seq(Pow(F.Tau, Seq(D(2), I("m"), Plus, D(1))), Eq, D(1));
    private static Formula Bijective(Formula f) => Seq(Seq(F.Operatorname, Grp(I("Bijective"))), Open, f, Close);
}
