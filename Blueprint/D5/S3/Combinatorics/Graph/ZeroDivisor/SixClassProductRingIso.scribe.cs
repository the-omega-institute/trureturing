using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class SixClassProductRingIsoDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-class support graph models the actual nonzero zero divisors of a product of three finite domains.",
        H("The native zero-divisor graph of three finite domains"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-class-product-ring-isomorphism"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassProductRingIso.exists_support_preserving_iso"),
                H("Support-preserving graph isomorphism"),
                StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ArithUnits/rather2026zerodivisor")),
                Blocks(Paragraph(Text("A nonzero zero divisor has nonempty support because it is nonzero. "
                    + "Any nonzero annihilator supplies a coordinate outside that support. Conversely, a tuple on a "
                    + "nonempty proper support is nonzero and is annihilated by the tuple with a one at an omitted "
                    + "coordinate and zeros elsewhere. A support fiber is indexed by the product of the numbers of "
                    + "nonzero values at its occupied coordinates. Multiplication vanishes exactly when the supports "
                    + "are disjoint, which also forces the two vertices to be distinct."))),
                DescribeRole.Theorem),
            Paragraph(Text("For distinct primes p, q and r, use the public Chinese remainder equivalence to "
                + "identify ZMod (pqr) with the product of ZMod p, ZMod q and ZMod r. The resulting graph "
                + "isomorphism has weights p-1, q-1 and r-1. This realizes the six classes of Rather's "
                + "Theorem 4.1 on the actual ring vertices. https://arxiv.org/abs/2606.04789v1")))));

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Instance(string name, Formula type) =>
        F.Seq(F.OpenBracket, Call(name, type), F.CloseBracket);

    private static Formula Statement()
    {
        var r = Id("R");
        var i = Id("i");
        var e = Id("e");
        var f = Id("f");
        var v = Id("v");
        var coordinates = Call("Fin", Num(3));
        var factor = Call("K", i);
        Formula Weight(int index) => Subtract(Call("card", Call("K", Num(index))), Num(1));
        var graph = Call("H", Weight(0), Weight(1), Weight(2));
        var vertex = Call("Vertex", Weight(0), Weight(1), Weight(2));
        var product = F.Seq(F.Prod, F.Underscore, F.Grp(i, F.Sp, F.InMacro, F.Sp, coordinates),
            F.Sp, factor);
        var ringEquiv = Call("RingIso", r, product);
        var iso = Call("GraphIso", graph, Call("NativeGraph", r));
        var preserves = Equal(Call("support", e, Call("value", Call("f", v))), Call("support", v));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("f"), iso,
            All("v", vertex, preserves));
        var factorInstances = F.Seq(Instance("CommRing", factor), F.Sp,
            Instance("Nontrivial", factor), F.Sp, Instance("Fintype", factor), F.Sp,
            Instance("NoZeroDivisors", factor));
        return All("R", Id("Type"), All("K", new Formula.TypeArrow(coordinates, Id("Type")),
            F.Seq(Instance("CommRing", r), F.Sp,
                F.Open, All("i", coordinates, factorInstances), F.Close, F.Sp,
                All("e", ringEquiv, exists))));
    }
}
