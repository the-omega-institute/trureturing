using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ResidueRings;

internal sealed class MesyanPrimeQuantaleDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/L/ArithUnits/mesyan2026quantales";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The additive-submonoid quantale determines a unital prime-characteristic ring up to the prime-field exception.",
        H("Prime-characteristic reconstruction in Mesyan's Question 33"),
        Blocks(Describe.Lean(
            DescribeId.Create("mesyan-question-33-prime-characteristic-classification"),
            DeclarationHandle.Create("D5/S3/Arith/ResidueRings/MesyanPrimeQuantale.classify_prime"),
            H("Classification of prime-characteristic additive-submonoid quantales"),
            StatementSource.FromAuthor(ClassificationStatement()),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
            Blocks(
                Paragraph(Text("Let R and S be associative unital rings of prime characteristics p and q, "
                    + "respectively. The carrier universe levels u and v are independent. The rings may be noncommutative "
                    + "and have infinite dimension over their prime fields. AddSubmonoid denotes the lattice of all "
                    + "additive submonoids, ordered by inclusion. "
                    + "Its product is the least additive submonoid containing the ordered pairwise products. "
                    + "This is the positive finite sum product of Definition 4, since zero is a product of two zeros. "
                    + "An order isomorphism preserves arbitrary joins, so multiplication preservation makes "
                    + "it a quantale isomorphism. "), Ref(Source), Text(".")),
                Paragraph(Text("An additive submonoid is a subspace over the prime field. The join of two distinct "
                    + "atoms has p + 1 atoms below it, so the order determines p as soon as there are two atoms. "
                    + "Dimension one gives a prime field, and all prime fields have the same two-element quantale. "
                    + "At a common prime the prime-field case also gives a ring isomorphism. At distinct primes "
                    + "it is the only possible collision.")),
                Paragraph(Text("In dimension two, a basis consisting of the unit and a nonscalar element reduces "
                    + "the ring to a finite field of order p², a product of two copies of the prime field, or the "
                    + "dual numbers. The field has no zero product of atoms. The split product has a zero product "
                    + "of distinct atoms, and every atom has nonzero square. The dual numbers have a square-zero atom.")),
                Paragraph(Text("In rank at least three, choose a complement to the unit line and transport it through "
                    + "the submodule order isomorphism. Projective points outside the complement give affine coordinates. "
                    + "The intersection of a line through two chart points with the complement determines their difference "
                    + "direction. Parallelograms give additivity for independent directions, and an auxiliary independent "
                    + "direction extends it to dependent pairs. Additivity implies prime-field linearity. The resulting "
                    + "lift acts on all singleton spans, including the zero span.")),
                Paragraph(Text("Normalize the lift to fix the unit. For each nonzero left multiplier, the transported "
                    + "linear maps have the same image span on every input. Evaluating at the unit fixes the "
                    + "proportionality factor and gives multiplicativity in the original order. The resulting ring "
                    + "isomorphism realizes the given lattice map in rank at least three. The dimension-two conclusion "
                    + "requires only existence of a ring isomorphism. Conversely a ring isomorphism transports all "
                    + "submonoids and their products. The second clause of Question 33 concerns arbitrary unital rings."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("mesyan-2026-question-33-prime-characteristic-reconstruction"),
                ResolutionKind.Proved)))));

    private static Formula Parens(Formula body) => Seq(Open, body, Close);

    private static Formula Typed(Formula names, Formula type) => Parens(Seq(names, Colon, Sp, type));

    private static Formula Bind(Formula quantifier, Formula names, Formula type, Formula body) =>
        Seq(quantifier, Sp, Typed(names, type), Comma, Sp, body);

    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket);

    private static Formula PrimeFact(Formula p) =>
        Instance(Apply("Fact", Seq(F.Id("Nat"), Dot, F.Id("Prime"), Parens(p))));

    private static Formula Apply(string name, Formula argument) =>
        Seq(F.Id(name), Parens(argument));

    private static Formula Apply(string name, Formula first, Formula second) =>
        Apply(name, Seq(first, Comma, Sp, second));

    private static Formula Product(Formula left, Formula right) => Seq(left, Sp, Cdot, Sp, right);

    private static Formula ClassificationStatement()
    {
        Formula r = F.Id("R");
        Formula s = F.Id("S");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula a = F.Id("A");
        Formula b = F.Id("B");
        Formula source = Apply("AddSubmonoid", r);
        Formula target = Apply("AddSubmonoid", s);
        Formula preservesProduct = Seq(Apply("f", Product(a, b)), Sp, Eq, Sp,
            Product(Apply("f", a), Apply("f", b)));
        Formula quantaleIso = Bind(Exists, F.Id("f"), Apply("OrderIso", source, target),
            Bind(Forall, Seq(a, Sp, b), source, preservesProduct));
        Formula ringsIso = Apply("Nonempty", Apply("RingEquiv", r, s));
        Formula primeFields = Seq(Apply("Nonempty", Apply("RingEquiv", Apply("ZMod", p), r)),
            Sp, Land, Sp, Apply("Nonempty", Apply("RingEquiv", Apply("ZMod", q), s)));
        Formula classification = Seq(Parens(quantaleIso), Sp, Leftrightarrow, Sp,
            Parens(Seq(ringsIso, Sp, Lor, Sp, Parens(primeFields))));
        return Disp(Seq(Forall, Sp,
            Typed(Seq(p, Sp, q), Seq(Mathbb, Grp(F.Id("N")))), Sp,
            PrimeFact(p), Sp, PrimeFact(q), Sp,
            Typed(r, Seq(F.Id("Type"), Sp, F.Id("u"))), Sp,
            Typed(s, Seq(F.Id("Type"), Sp, F.Id("v"))), Sp,
            Instance(Apply("Ring", r)), Sp, Instance(Apply("Ring", s)), Sp,
            Instance(Apply("CharP", r, p)), Sp, Instance(Apply("CharP", s, q)),
            Comma, Sp, classification));
    }
}
