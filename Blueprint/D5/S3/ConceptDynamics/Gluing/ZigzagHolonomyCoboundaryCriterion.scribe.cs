using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Gluing;

internal sealed class ZigzagHolonomyCoboundaryCriterionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.";

    private const string LiteratureNote = "D5/L/ConceptDynamics/zaslavsky1989biased";

    private static readonly Formula Vertices = F.Id("V");
    private static readonly Formula Values = F.Id("G");
    private static readonly Formula Gain = F.Id("gain");
    private static readonly Formula Potential = F.Id("f");
    private static readonly Formula OtherPotential = Seq(F.Id("f"), Apos);
    private static readonly Formula Factor = F.Id("c");
    private static readonly Formula Source = F.Id("a");
    private static readonly Formula Target = F.Id("b");
    private static readonly Formula Arrow = F.Id("e");
    private static readonly Formula Zigzag = F.Id("p");
    private static readonly Formula Component = F.Id("K");
    private static readonly Formula BasePoint = F.Id("r");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A function on the vertices of a quiver is a potential for group gains exactly when "
            + "the weight of every zigzag path telescopes against it. A potential exists "
            + "exactly when every closed zigzag has holonomy one, and one base point in each "
            + "weakly connected component suffices; the potentials then form a single free "
            + "orbit under left multiplication by functions on the weakly connected components.",
        H("Zigzag Holonomy Coboundary Criterion"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-gain"),
                DeclarationHandle.Create(Module + "signedGain"),
                H("Signed gains on the symmetrized quiver"),
                StatementSource.FromAuthor(SignedGainFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An arrow of Symmetrify(V) from a to b is either inl(e) for an arrow "
                        + "e from a to b of V or inr(e) for an arrow e from b to a of V. "
                        + "The signed gain of a forward arrow is its gain and the signed gain "
                        + "of a reversed arrow is the inverse gain, so reversing an arrow of "
                        + "Symmetrify(V) inverts its signed gain."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("potential-iff-forall-weight-eq-inv-mul"),
                DeclarationHandle.Create(Module + "potential_iff_forall_weight_eq_inv_mul"),
                H("Potentials are the functions against which zigzag weights telescope"),
                StatementSource.FromAuthor(TelescopeFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A path of Symmetrify(V) is a zigzag path of V. Its weight is the "
                            + "ordered product of the signed gains of its arrows, first arrow "
                            + "leftmost, and the empty path has weight one. The path need not "
                            + "be closed.")),
                    Paragraph(Text(
                        "If f is a potential, induction on the path gives the right side: "
                            + "the empty path at a has weight f(a)^{-1} f(a) = 1. Appending a "
                            + "forward arrow e from b to c multiplies f(a)^{-1} f(b) by "
                            + "gain(e) = f(b)^{-1} f(c), and appending a reversed arrow e from "
                            + "c to b multiplies it by gain(e)^{-1} = f(c)^{-1} f(b); in both "
                            + "cases the product is f(a)^{-1} f(c).")),
                    Paragraph(Text(
                        "Conversely, the path consisting of the single forward arrow inl(e) "
                            + "for an arrow e from a to b has weight gain(e), so the right side "
                            + "applied to that path is the coboundary equation for e."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-potential-iff-closed-zigzag-holonomy-eq-one"),
                DeclarationHandle.Create(
                    Module + "exists_potential_iff_closed_zigzag_holonomy_eq_one"),
                H("Coboundary gains are exactly the gains with trivial zigzag holonomy"),
                StatementSource.FromAuthor(CriterionFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(LiteratureNote)),
                Blocks(
                    Paragraph(Text(
                        "V is a type of any universe whose arrow types lie in one fixed "
                            + "universe of types, and G is any group. A path of Symmetrify(V) "
                            + "is a zigzag path of V. Its weight is the ordered product of the "
                            + "signed gains of its arrows, first arrow leftmost, and the empty "
                            + "path has weight one.")),
                    Paragraph(Text(
                        "If f is a vertex potential, the weight of every zigzag path from a "
                            + "to b telescopes to f(a)^{-1} f(b), so every closed zigzag has "
                            + "weight one. Conversely, fix a representative of every weakly "
                            + "connected component and, for each vertex v, a zigzag path from "
                            + "the representative of its component to v; let f(v) be the "
                            + "weight of that path. The endpoints of an arrow e from a to b lie "
                            + "in one component. The path to a, followed by e and by the "
                            + "reversed path to b, is closed at their common representative. "
                            + "Reversal inverts weights, so this closed zigzag has weight "
                            + "f(a) gain(e) f(b)^{-1}, and its triviality gives "
                            + "gain(e) = f(a)^{-1} f(b).")),
                    Paragraph(Text(
                        "No connectivity, finiteness or commutativity is assumed, and loops, "
                            + "parallel arrows and antiparallel arrows are allowed. The "
                            + "hypothesis ranges over all closed zigzag paths, including paths "
                            + "that repeat vertices or arrows; a restriction to simple cycles is "
                            + "not asserted. Directed cycles do not suffice: two parallel arrows "
                            + "from a to b with gains g and 1 contain no directed cycle, yet the "
                            + "closed zigzag along the first arrow and back along the second has "
                            + "weight g, so no potential exists when g differs from 1.")),
                    Paragraph(Text(
                        "For a relation adj on V with transition values t(u, v), the quiver "
                            + "whose arrows from u to v are the proofs of adj(u, v), with gain "
                            + "t(u, v), turns the left side into the existence of f with "
                            + "t(u, v) = f(u)^{-1} f(v) whenever adj(u, v). This is the "
                            + "coboundary convention of "),
                        Ref("D5/S3/ConceptDynamics/Gluing/GlobalFrameCoboundaryCriterion"),
                        Text(".")),
                    Paragraph(Text(
                        "For gain graphs, balance is classically defined through cycles: a "
                            + "gain graph is balanced when the gain around every cycle is the "
                            + "identity, and it is balanced exactly when switching by a vertex "
                            + "function makes every gain the identity. The statement here "
                            + "quantifies over all closed zigzag paths of a quiver rather than "
                            + "over cycles, so it does not by itself yield the classical "
                            + "criterion stated for cycles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-potential-iff-component-base-holonomy-eq-one"),
                DeclarationHandle.Create(
                    Module + "exists_potential_iff_component_base_holonomy_eq_one"),
                H("One base point per component suffices"),
                StatementSource.FromAuthor(BaseCriterionFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(LiteratureNote)),
                Blocks(
                    Paragraph(Text(
                        "Here mk(r) is the weakly connected component of r. The right side "
                            + "tests only the closed zigzag paths at one chosen vertex of each "
                            + "component, while the criterion above tests the closed zigzag "
                            + "paths at every vertex.")),
                    Paragraph(Text(
                        "If f is a potential, every closed zigzag path at r has weight "
                            + "f(r)^{-1} f(r) = 1, and every component is mk(r) for some "
                            + "vertex r. Conversely, let p be a closed zigzag path at a and r "
                            + "the chosen vertex of the component of a. A zigzag path q from r "
                            + "to a exists, and q followed by p and by the reversal of q is "
                            + "closed at r. Its weight w(q) w(p) w(q)^{-1} is one, hence "
                            + "w(p) = 1, and the criterion above gives a potential."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("potentials-eq-range-component-mul-and-injective"),
                DeclarationHandle.Create(
                    Module + "potentials_eq_range_component_mul_and_injective"),
                H("Potentials are parametrized injectively by factors on components"),
                StatementSource.FromAuthor(ClassificationFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(LiteratureNote)),
                Blocks(
                    Paragraph(Text(
                        "Here mk(a) is the weakly connected component of a, and the map in "
                            + "both conjuncts sends a factor c on the components to the left "
                            + "translate of the given potential f whose value at a is "
                            + "c(mk(a)) f(a). The set equality says that a function is a "
                            + "potential exactly when it is such a translate, and injectivity "
                            + "says that the factor is determined by the translate; together "
                            + "they give, for every potential, exactly one factor.")),
                    Paragraph(Text(
                        "If f' is a potential and r is the representative of the component "
                            + "of a, the two telescoped weights of one zigzag path from r to a "
                            + "give f(r)^{-1} f(a) = f'(r)^{-1} f'(a), hence "
                            + "f'(a) = f'(r) f(r)^{-1} f(a), which is the translate by the "
                            + "factor sending each component to f'(r) f(r)^{-1} at its "
                            + "representative r. Conversely, the endpoints of an arrow share a "
                            + "component, and a common left factor cancels in the coboundary "
                            + "of a translate. Two factors c and d with equal translates satisfy "
                            + "c(mk(a)) f(a) = d(mk(a)) f(a), hence agree at mk(a) after "
                            + "cancelling f(a) on the right, and every component is mk(a) for "
                            + "some a.")),
                    Paragraph(Text(
                        "The factor multiplies on the left because gains are written as "
                            + "f(a)^{-1} f(b). Together with the criterion, the potentials of a "
                            + "balanced gain form a single free orbit, that is a torsor, of the "
                            + "group of functions from components to G acting by left "
                            + "multiplication."))),
                DescribeRole.Theorem))));

    private static Formula SignedGainFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Context(),
        Forall, Sp, Source, Comma, Sp, Target, Colon, Sp, Vertices, Comma, Sp,
        Forall, Sp, Arrow, Colon, Sp, Hom(Source, Target), Comma, RowBreak, Grp(),
        App(SignedGain(), App(Op("inl"), Arrow)), Sp, Eq, Sp, App(Gain, Arrow), Sp,
        Land, Sp,
        App(SignedGain(), App(Op("inr"), Arrow)), Sp, Eq, Sp, Inv(App(Gain, Arrow)), Dot,
        End, Grp(F.Id("gathered"))));

    private static Formula CriterionFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Context(),
        Open, Exists, Sp, Potential, Colon, Sp, Vertices, Sp, To, Sp, Values, Comma, Sp,
        Coboundary(Potential), Close, Sp, Iff, RowBreak, Grp(),
        Open, Forall, Sp, Source, Colon, Sp, Vertices, Comma, Sp,
        Forall, Sp, Zigzag, Colon, Sp, ZigzagPath(Source, Source), Comma, Sp,
        App(Op("weight"), SignedGain(), Zigzag), Sp, Eq, Sp, D(1), Close, Dot,
        End, Grp(F.Id("gathered"))));

    private static Formula TelescopeFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Context(),
        Forall, Sp, Potential, Colon, Sp, Vertices, Sp, To, Sp, Values, Comma, Sp,
        Open, Coboundary(Potential), Close, Sp, Iff, RowBreak, Grp(),
        Open, Forall, Sp, Source, Comma, Sp, Target, Colon, Sp, Vertices, Comma, Sp,
        Forall, Sp, Zigzag, Colon, Sp, ZigzagPath(Source, Target), Comma, Sp,
        App(Op("weight"), SignedGain(), Zigzag), Sp, Eq, Sp,
        Inv(App(Potential, Source)), Sp, App(Potential, Target), Close, Dot,
        End, Grp(F.Id("gathered"))));

    private static Formula BaseCriterionFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Context(),
        Open, Exists, Sp, Potential, Colon, Sp, Vertices, Sp, To, Sp, Values, Comma, Sp,
        Coboundary(Potential), Close, Sp, Iff, RowBreak, Grp(),
        Open, Forall, Sp, Component, Colon, Sp,
        App(Op("WeaklyConnectedComponent"), Vertices), Comma, Sp,
        Exists, Sp, BasePoint, Colon, Sp, Vertices, Comma, Sp,
        App(Op("mk"), BasePoint), Sp, Eq, Sp, Component, Sp, Land, RowBreak, Grp(),
        Forall, Sp, Zigzag, Colon, Sp, ZigzagPath(BasePoint, BasePoint), Comma, Sp,
        App(Op("weight"), SignedGain(), Zigzag), Sp, Eq, Sp, D(1), Close, Dot,
        End, Grp(F.Id("gathered"))));

    private static Formula ClassificationFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Context(),
        Forall, Sp, Potential, Colon, Sp, Vertices, Sp, To, Sp, Values, Comma, Sp,
        Open, Coboundary(Potential), Close, Sp, Rightarrow, RowBreak, Grp(),
        OpenBrace, OtherPotential, Colon, Sp, Vertices, Sp, To, Sp, Values, Sp, Mid, Sp,
        Coboundary(OtherPotential), CloseBrace, RowBreak, Grp(),
        Eq, Sp, App(Op("range"), ComponentTranslate()), RowBreak, Grp(),
        Land, Sp, App(Op("Injective"), ComponentTranslate()), Dot,
        End, Grp(F.Id("gathered"))));

    private static Formula ComponentTranslate() => Seq(
        Open, Factor, Colon, Sp, App(Op("WeaklyConnectedComponent"), Vertices), Sp, To, Sp,
        Values, Close, Sp, Mapsto, Sp,
        Open, Source, Colon, Sp, Vertices, Close, Sp, Mapsto, Sp,
        App(Factor, App(Op("mk"), Source)), Sp, App(Potential, Source));

    private static Formula Context() => Seq(
        Forall, Sp, Vertices, Colon, Sp, Op("Type"), Comma, Sp,
        OpenBracket, Call("Quiver", Vertices), CloseBracket, Comma, Sp,
        Forall, Sp, Values, Colon, Sp, Op("Type"), Comma, Sp,
        OpenBracket, Call("Group", Values), CloseBracket, Comma, RowBreak, Grp(),
        Forall, Sp, Gain, Colon, Sp,
        Forall, Sp, Source, Comma, Sp, Target, Colon, Sp, Vertices, Comma, Sp,
        Open, Hom(Source, Target), Close, Sp, To, Sp, Values, Comma, RowBreak, Grp());

    private static Formula Coboundary(Formula potential) => Seq(
        Forall, Sp, Source, Comma, Sp, Target, Colon, Sp, Vertices, Comma, Sp,
        Forall, Sp, Arrow, Colon, Sp, Hom(Source, Target), Comma, Sp,
        App(Gain, Arrow), Sp, Eq, Sp,
        Inv(App(potential, Source)), Sp, App(potential, Target));

    private static Formula ZigzagPath(Formula start, Formula finish) => Seq(
        Op("Path"), Underscore, Grp(App(Op("Symmetrify"), Vertices)),
        Open, start, Comma, Sp, finish, Close);

    private static Formula SignedGain() => App(Op("signedGain"), Gain);

    private static Formula Hom(Formula start, Formula finish) =>
        Seq(start, Sp, Longrightarrow, Sp, finish);

    private static Formula Inv(Formula value) =>
        Seq(value, Caret, Grp(Seq(Minus, D(1))));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula App(Formula function, params Formula[] arguments)
    {
        var items = new List<Formula> { function, Open };
        for (var index = 0; index < arguments.Length; index++)
        {
            if (index > 0)
            {
                items.Add(Comma);
                items.Add(Sp);
            }

            items.Add(arguments[index]);
        }

        items.Add(Close);
        return Seq([.. items]);
    }
}
