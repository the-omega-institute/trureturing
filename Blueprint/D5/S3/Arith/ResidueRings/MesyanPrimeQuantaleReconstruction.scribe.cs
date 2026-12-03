using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ResidueRings;

internal sealed class MesyanPrimeQuantaleReconstructionDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/L/ArithUnits/mesyan2026quantales";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In rank at least three, the unit line and ordered submodule products recover ring multiplication.",
        H("Ring reconstruction from submodule order isomorphisms"),
        Blocks(Describe.Lean(
            DescribeId.Create("mesyan-prime-characteristic-submodule-reconstruction"),
            DeclarationHandle.Create(
                "D5/S3/Arith/ResidueRings/MesyanPrimeQuantaleReconstruction.ringEquiv_of_submodule_iso"),
            H("The given submodule order isomorphism is induced by a ring equivalence"),
            StatementSource.FromAuthor(ReconstructionStatement()),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
            Blocks(
                Paragraph(Text("Let R and S be associative unital rings of the same prime characteristic p. "
                    + "The rings may be noncommutative, the carrier universe levels u and v are independent, and "
                    + "rank means cardinal rank over ZMod p, including infinite rank. The hypotheses say "
                    + "that R has rank at least three and that the order isomorphism f carries the line "
                    + "spanned by one to the corresponding line and preserves the ordered products of "
                    + "submodules. A product is the span of all ordered products of elements.")),
                Paragraph(Text("A complement to the unit line gives affine coordinates on the projective "
                    + "points outside that complement. The submodule order isomorphism transports lines "
                    + "and their intersections with the complement. It therefore preserves the directions "
                    + "of the affine chart, giving a linear lift on all singleton spans.")),
                Paragraph(Text("Rescale the lift to carry one to one. For each nonzero left multiplier, "
                    + "preservation of submodule products gives two linear maps that have equal image "
                    + "spans at every input and agree at one. This determines the maps and recovers ordered "
                    + "ring multiplication. The resulting ring equivalence g induces f on every submodule, "
                    + "via the ZMod-linear map obtained from the additive part of g."))),
            DescribeRole.Theorem))));

    private static Formula Parens(Formula body) => Seq(Open, body, Close);

    private static Formula Typed(Formula name, Formula type) => Parens(Seq(name, Colon, Sp, type));

    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket);

    private static Formula Qualified(string owner, string name) => Seq(F.Id(owner), Dot, F.Id(name));

    private static Formula Apply(Formula function, Formula argument) => Seq(function, Parens(argument));

    private static Formula Apply(string function, Formula argument) => Apply(F.Id(function), argument);

    private static Formula Pair(Formula first, Formula second) => Seq(first, Comma, Sp, second);

    private static Formula Product(Formula left, Formula right) => Seq(left, Sp, Cdot, Sp, right);

    private static Formula UnitLine(Formula field, Formula ring) =>
        Apply(Qualified("Submodule", "span"),
            Pair(field, Seq(OpenBrace, Typed(D(1), ring), CloseBrace)));

    private static Formula ReconstructionStatement()
    {
        Formula p = F.Id("p");
        Formula r = F.Id("R");
        Formula s = F.Id("S");
        Formula f = F.Id("f");
        Formula g = F.Id("g");
        Formula a = F.Id("P");
        Formula b = F.Id("Q");
        Formula field = Apply("ZMod", p);
        Formula source = Apply("Submodule", Pair(field, r));
        Formula target = Apply("Submodule", Pair(field, s));
        Formula rank = Seq(D(3), Sp, Le, Sp, Apply(Qualified("Module", "rank"), Pair(field, r)));
        Formula unit = Seq(Apply(f, UnitLine(field, r)), Sp, Eq, Sp, UnitLine(field, s));
        Formula preservesProduct = Seq(Forall, Sp, Typed(Seq(a, Sp, b), source), Comma, Sp,
            Apply(f, Product(a, b)), Sp, Eq, Sp, Product(Apply(f, a), Apply(f, b)));
        Formula linearMap = Apply(Qualified("AddMonoidHom", "toZModLinearMap"),
            Pair(p, Apply(Qualified("RingEquiv", "toAddMonoidHom"), g)));
        Formula induces = Seq(Exists, Sp, Typed(g, Apply("RingEquiv", Pair(r, s))), Comma, Sp,
            Forall, Sp, Typed(a, source), Comma, Sp,
            Apply(f, a), Sp, Eq, Sp, Apply(Qualified("Submodule", "map"), Pair(linearMap, a)));
        return Disp(Seq(Forall, Sp, Typed(p, Seq(Mathbb, Grp(F.Id("N")))), Sp,
            Instance(Apply("Fact", Apply(Qualified("Nat", "Prime"), p))), Sp,
            Typed(r, Seq(F.Id("Type"), Sp, F.Id("u"))), Sp,
            Typed(s, Seq(F.Id("Type"), Sp, F.Id("v"))), Sp,
            Instance(Apply("Ring", r)), Sp, Instance(Apply("Ring", s)), Sp,
            Instance(Apply("CharP", Pair(r, p))), Sp, Instance(Apply("CharP", Pair(s, p))), Sp,
            Comma, Sp, rank, Sp, Rightarrow, Sp,
            Forall, Sp, Typed(f, Apply("OrderIso", Pair(source, target))), Comma, Sp,
            unit, Sp, Rightarrow, Sp, Parens(preservesProduct), Sp, Rightarrow, Sp, induces));
    }
}
