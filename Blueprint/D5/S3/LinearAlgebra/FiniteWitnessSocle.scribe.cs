using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class FiniteWitnessSocleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/FiniteWitnessSocle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The absence of a nonzero ideal annihilated by a plane is equivalent to uniform classification of competing quotient ideals. Local socle restrictions give a sufficient test and characterize minimality over split residue fields.",
        H("Local socles and finite quotient witnesses"),
        Blocks(
            Paragraph(Text("For a finite scheme over a field K, an invertible section module is free of rank one on each local factor. Choose local generators to identify the section module with the regular module of the product. A closed subscheme given by an ideal I then has section module the quotient by I. Changing the generators acts by multiplication by units and preserves the supported socle subspaces.")),
            Node("factor-socle", "Socle supported at a single factor", "factorSocle",
                FactorSocle(), DescribeRole.Definition,
                "The single-coordinate map inserts a vector at index i and is zero in every other factor. The supported socle is the image under this map of the subspace defined by the displayed annihilation condition. Locality is a typeclass hypothesis. The definition applies without a finiteness assumption."),
            Node("socle-sufficiency", "Socle restrictions imply minimality", "no_proper_quotient_of_socle_surjective",
                SocleSufficiency(), DescribeRole.Theorem,
                "A nonzero ideal has nonzero projection to some local factor. Its last nonzero product with a power of the maximal ideal supplies a nonzero socle vector. The idempotent of that factor places the vector in the original ideal. The supported socle is finite-dimensional, so surjectivity onto its dual yields a functional in E that detects this vector."),
            Node("minimality", "Minimality detected by restriction to each local socle", "no_proper_quotient_iff",
                Minimality(), DescribeRole.Theorem,
                "The index type is arbitrary. Each residue field is K via its structure map. In that case a nonzero common-kernel vector in a supported socle generates a nonzero ideal contained in the common kernel because the residue action is scalar. Dualizing the evaluation pairing gives the test by surjectivity. A functional nonzero at both reduced factors gives a minimal line for two reduced points. This line has dimension one and the sum of the two socle duals has dimension two."),
            Node("quotient-span", "Vector span of a quotient", "quotientSpan",
                QuotientSpan(), DescribeRole.Definition,
                "For a finite union, B is its algebra and V is the space of ambient linear forms. The map s restricts the forms to B after trivializing the invertible sheaf. The annihilator of the inverse image of I is the vector span in the ambient dual. Equivalently, it is the image of the dual of restriction to B modulo I."),
            Node("span-intersection", "Span of the scheme intersection", "quotientSpan_sup_eq_inf",
                SpanIntersection(), DescribeRole.Theorem,
                "For finite embedded schemes, the sum of their ideals in the common union cuts out their scheme intersection. For the surjective restriction map, the additive subgroup preimage-of-sum law makes inverse image preserve this sum. Taking annihilators gives the displayed intersection law. In the projective application, separation through length 2r supplies the surjection for a union of two witnesses of length at most r. This is the algebraic form of Buczyński–Jelisiejew, Lemma 4.7(ii)–(iii), arXiv:1703.02770."),
            Node("competitor-containment", "Uniform containment of competing ideals", "finite_witness_span_iff_le",
                CompetitorContainment(), DescribeRole.Theorem,
                "Let I be the kernel of q and transport E by the dual of the composite of s with the underlying linear map of q. For each ideal J, the transported plane lies in the quotient span exactly when E annihilates the ideal image of J under q. Surjectivity supplies a preimage in J and then in V. If the competitor carries the plane, the span law places the plane in the span for the ideal sum of I and J. The annihilating-ideal condition forces the image of that sum to vanish, giving J contained in I. Conversely, J contained in I gives span inclusion by reversal under annihilation. To recover the annihilating-ideal condition from the uniform classification, take any ideal L of W annihilated by E and use its preimage under q as J. Its image is L, and the classification gives J contained in I, so L is zero."),
            Node("unique-witness", "Uniform equality of competing ideals", "finite_witness_unique",
                UniqueWitness(), DescribeRole.Theorem,
                "Containment and the displayed quotient dimension bound force equality of the ideals in finite-dimensional B. The quotients use the underlying K-submodules of the ideals. For necessity of the annihilating-ideal condition, the preimage of any annihilated ideal L contains the kernel of q, so it automatically meets the required quotient dimension bound. It also carries the plane, and the equality criterion forces the preimage to equal the kernel, making L zero. For B equal to the product of two copies of K and q the first projection, take s to be the identity, E the full dual of K and J the zero ideal. The competitor carries the plane and has quotient dimension two while the witness quotient has dimension one."),
            Paragraph(Text("For a single local factor that is a proper finite field extension of K, take the line spanned by a nonzero K-linear functional. This line detects every nonzero ideal because the only nonzero ideal is the whole field. The supported socle is the whole factor, whose K-dual has dimension greater than one. The line therefore satisfies the annihilating-ideal condition while failing the socle surjectivity test.")),
            Paragraph(Text("For the projective application, separation through length 2r makes restriction to the union of two witnesses of length at most r surjective. The coordinate maps onto the local factors of the first witness give their finite-dimensionality from B. Apply the sufficient socle theorem to its separate socle restrictions, then apply the uniform classifications. The first witness is contained as an embedded subscheme in each competitor carrying the plane, and the quotient dimension bound gives equality. Over an algebraically closed field the residue maps are surjective, so the standalone socle equivalence also recovers the separate tests from minimality.")),
            Paragraph(Text("The component correspondence in Conjecture 9 of Buczyńska, Buczyński and Gałązka, arXiv:2507.21586v2, still requires the Hilbert scheme of points, the universal finite flat family and its twisted section bundle with base change, the relative Grassmann incidence, and its proper projection with closed images. The open local socle bound and the nonempty open set of minimal planes must be connected to this incidence, with low-socle exhaustion, padding and the choice of a witness outside the other Hilbert components to compare maximal images. The sufficiently ample embedding hypothesis and the Veronese separation bound still need formal statements.")))));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Arrow(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula Product() => Call("DependentProduct", F.Id("A"));
    private static Formula Factor(Formula i) => Call("A", i);
    private static Formula Socle(Formula i) => Call("factorSocle", F.Id("A"), i);
    private static Formula Span(Formula ideal) => Call("quotientSpan", F.Id("s"), ideal);
    private static Formula Dimension(Formula ideal) =>
        Call("finrank", F.Id("K"), Call("Quotient", F.Id("B"), RestrictScalars(ideal)));
    private static Formula Kernel() => Call("ker", F.Id("q"));
    private static Formula Le(Formula left, Formula right) => Seq(left, Sp, Leq, Sp, right);
    private static Formula Mem(Formula element, Formula container) => Seq(element, Sp, InMacro, Sp, container);
    private static Formula Surj(Formula map) => Call("Surjective", map);
    private static Formula SocleTests() =>
        All("i", F.Id("idx"), Surj(Call("dualRestrict", F.Id("E"), Socle(F.Id("i")))));

    private static Formula LocalContext(string indexType, string familyType, Formula body) =>
        All("K", F.Id("Fields"),
            All("idx", F.Id(indexType),
                All("A", Call(familyType, F.Id("K"), F.Id("idx")), body)));

    private static Formula AmbientContext(bool finite, Formula body) =>
        All("B", Call(finite ? "FiniteDimensionalCommAlgebras" : "CommAlgebras", F.Id("K")),
            All("V", Call("VectorSpaces", F.Id("K")),
                All("s", Call("LinearMaps", F.Id("K"), F.Id("V"), F.Id("B")), body)));

    private static Formula ResidueMaps() =>
        All("i", F.Id("idx"), Surj(Call("algebraMap", F.Id("K"), Call("ResidueField", Factor(F.Id("i"))))));

    private static Formula FactorSocle()
    {
        Formula i = F.Id("i"), a = F.Id("a"), x = F.Id("x"), y = F.Id("y");
        Formula killed = All("a", Factor(i),
            Arrow(Mem(a, Call("maximalIdeal", Factor(i))), Equal(Multiply(a, x), D(0))));
        Formula witness = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            Factor(i), new Formula.Logic(Equal(Call("single", i, x), y), FormulaLogicOperator.And, killed));
        return LocalContext("Type", "LocalAlgebraFamilies", All("i", F.Id("idx"),
            All("y", Product(), Iff(Mem(y, Socle(i)), witness))));
    }

    private static Formula RestrictScalars(Formula ideal) =>
        Call("restrictScalars", F.Id("K"), ideal);

    private static Formula DetectsIdeals(Formula algebra)
    {
        Formula ideal = F.Id("L");
        Formula descends = Le(F.Id("E"), Call("dualAnnihilator", RestrictScalars(ideal)));
        return All("L", Call("Ideal", algebra), Arrow(descends, Equal(ideal, F.Id("bot"))));
    }

    private static Formula DualSubspaces(Formula algebra) =>
        Call("Subspaces", F.Id("K"), Call("Dual", F.Id("K"), algebra));

    private static Formula SocleSufficiency() =>
        LocalContext("Type", "FiniteDimensionalLocalAlgebraFamilies",
            All("E", DualSubspaces(Product()), Arrow(SocleTests(), DetectsIdeals(Product()))));

    private static Formula Minimality() =>
        LocalContext("Type", "FiniteDimensionalLocalAlgebraFamilies", Arrow(ResidueMaps(),
            All("E", DualSubspaces(Product()), Iff(DetectsIdeals(Product()), SocleTests()))));

    private static Formula QuotientSpan()
    {
        Formula i = F.Id("I");
        Formula preimage = Call("comap", F.Id("s"), RestrictScalars(i));
        return All("K", F.Id("Fields"), AmbientContext(false, All("I", Call("Ideal", F.Id("B")),
            Equal(Span(i), Call("dualAnnihilator", preimage)))));
    }

    private static Formula SpanIntersection()
    {
        Formula i = F.Id("I"), j = F.Id("J");
        Formula law = Equal(Span(Call("sup", i, j)), Call("inf", Span(i), Span(j)));
        return All("K", F.Id("Fields"), AmbientContext(false, Arrow(Surj(F.Id("s")),
            All("I", Call("Ideal", F.Id("B")), All("J", Call("Ideal", F.Id("B")), law)))));
    }

    private static Formula CarriesPlane()
    {
        Formula composite = Call("comp", Call("toLinearMap", F.Id("q")), F.Id("s"));
        Formula image = Call("map", Call("dualMap", composite), F.Id("E"));
        return Le(image, Span(F.Id("J")));
    }

    private static Formula CompetitorContainment() =>
        WitnessContext(false, Iff(CarriesPlane(), Le(F.Id("J"), Kernel())));

    private static Formula UniqueWitness()
    {
        Formula j = F.Id("J");
        Formula tests = new Formula.Logic(CarriesPlane(), FormulaLogicOperator.And,
            Le(Dimension(j), Dimension(Kernel())));
        return WitnessContext(true, Iff(Equal(j, Kernel()), tests));
    }

    private static Formula WitnessContext(bool finite, Formula classification)
    {
        Formula w = F.Id("W"), q = F.Id("q");
        Formula competitors = All("J", Call("Ideal", F.Id("B")), classification);
        return All("K", F.Id("Fields"), AmbientContext(finite, Arrow(Surj(F.Id("s")),
            All("W", Call("CommAlgebras", F.Id("K")),
                All("q", Call("AlgebraMaps", F.Id("K"), F.Id("B"), w),
                    Arrow(Surj(q), All("E", DualSubspaces(w), Iff(DetectsIdeals(w), competitors))))))));
    }
}
