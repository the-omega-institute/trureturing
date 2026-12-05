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

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Group gains on a quiver are vertex coboundaries exactly when every closed zigzag has "
            + "holonomy one; the potentials are then the left translates of one potential by "
            + "factors constant on weakly connected components.",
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
                        "The criterion is the classical balance formulation for gain graphs: "
                            + "a gain graph is balanced exactly when switching by a vertex "
                            + "function makes every gain the identity. The literature "
                            + "acknowledgement concerns this classical core. The formulation "
                            + "for arbitrary quivers over all closed zigzag paths is not "
                            + "attributed as a bundle to the cited paper."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("potential-iff-eq-component-mul"),
                DeclarationHandle.Create(Module + "potential_iff_eq_component_mul"),
                H("Potentials differ by factors constant on components"),
                StatementSource.FromAuthor(ClassificationFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(LiteratureNote)),
                Blocks(
                    Paragraph(Text(
                        "Here mk(a) is the weakly connected component of a. Given one "
                            + "potential f, a function f' is a potential exactly when it is the "
                            + "left translate of f by a factor c that depends only on the "
                            + "component. If f' is a potential and r is the representative of "
                            + "the component of a, the two telescoped weights of one zigzag path "
                            + "from r to a give f(r)^{-1} f(a) = f'(r)^{-1} f'(a), hence "
                            + "f'(a) = f'(r) f(r)^{-1} f(a). Conversely, the endpoints of an "
                            + "arrow share a component, and a common left factor cancels in "
                            + "f'(a)^{-1} f'(b).")),
                    Paragraph(Text(
                        "The factor multiplies on the left because gains are written as "
                            + "f(a)^{-1} f(b). Together with the criterion, the potentials of a "
                            + "balanced gain form one orbit of the group of functions from "
                            + "components to G acting by left multiplication."))),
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

    private static Formula ClassificationFormula() => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Context(),
        Forall, Sp, Potential, Colon, Sp, Vertices, Sp, To, Sp, Values, Comma, Sp,
        Open, Coboundary(Potential), Close, Sp, Rightarrow, RowBreak, Grp(),
        Forall, Sp, OtherPotential, Colon, Sp, Vertices, Sp, To, Sp, Values, Comma, Sp,
        Open, Open, Coboundary(OtherPotential), Close, Sp, Iff, RowBreak, Grp(),
        Open, Exists, Sp, Factor, Colon, Sp,
        App(Op("WeaklyConnectedComponent"), Vertices), Sp, To, Sp, Values, Comma, Sp,
        Forall, Sp, Source, Colon, Sp, Vertices, Comma, Sp,
        App(OtherPotential, Source), Sp, Eq, Sp,
        App(Factor, App(Op("mk"), Source)), Sp, App(Potential, Source), Close, Close, Dot,
        End, Grp(F.Id("gathered"))));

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
