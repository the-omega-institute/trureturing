using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.NestedTowers;

internal sealed class LayerStacksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of stacks of consecutive layers that occur in towers of tiles is given by an exact "
        + "formula for every readout, and the entropy per layer does not depend on the readout.",
        H("Counting stacks of consecutive layers"),
        Blocks(
            Paragraph(
                Text("Fix an alphabet "),
                M(F.Id("A")),
                Text(", an index set "),
                M(F.Id("I")),
                Text(" with a marked index "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(", and a map "),
                M(F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A")),
                Text(", called the readout. A tile is a square table "),
                M(F.Id("t"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                Text(" of letters with rows and columns indexed by "),
                M(F.Id("I")),
                Text(". A tower is a bi-infinite sequence "),
                M(
                    Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp,
                    Mathbb, Grp(F.Id("Z")))),
                Text(" of tiles in which the row "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" of each tile lists the readouts of all rows of the tile below it: "),
                M(
                    F.Id("w"), Underscore, Grp(F.Id("k"), Plus, D(1)), Open, F.Id("i"), Underscore, Grp(D(0)), Comma,
                    Sp, F.Id("j"), Close, Eq, F.Id("q"), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("j"),
                    Comma, Sp, Cdot, Close, Close),
                Text(".")),
            Paragraph(
                Text("How many different stacks of "),
                M(F.Id("L")),
                Text(" consecutive layers occur in towers? The bodies, that is the rows other than "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(", are free. They form the set "),
                M(Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close),
                Text(" and give "),
                M(F.Id("N"), Caret, Grp(F.Id("L"))),
                Text(" choices, where "),
                M(
                    F.Id("N"), Eq, Lvert, Sp, F.Id("A"), Sp, Rvert, Caret, Grp(F.Id("m"), Open, F.Id("m"), Minus,
                    D(1), Close)),
                Text(" and "),
                M(F.Id("m")),
                Text(" is the number of indices. In addition the window of the lowest layer shows some "
                    + "information about the layers below the stack. The formula measures this information "
                    + "exactly.")),
            Definition("tower-layer-stacks-layer-stacks", "layerStacks", "Stacks that occur in towers",
                LayerStacksFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(F.Id("w")),
                    Text(" runs over all towers for the readout "),
                    M(F.Id("q")),
                    Text("."))),
            Definition("tower-layer-stacks-coarse-step", "coarseStep", "One step of the corner letter",
                CoarseStepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A window contains readouts, so away from the corner its letters lie in the image "),
                    M(F.Id("q"), Open, F.Id("A"), Caret, Grp(F.Id("I")), Close),
                    Text(" of the readout. If the corner letter lies in "),
                    M(F.Id("S")),
                    Text(", the possible readouts of the window form this set."))),
            Definition("tower-layer-stacks-persistent-letters", "persistentLetters", "Persistent letters",
                PersistentLettersFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("These letters survive every number of steps. They are the letters that a hidden "
                        + "corner can have with an infinite past below it."))),
            Theorem("tower-layer-stacks-ncard-layer-stacks", "ncard_layerStacks", "The number of stacks and the entropy",
                NcardLayerStacksFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The three factors have a direct meaning. The lowest window has "),
                    M(F.Id("m"), Minus, D(1)),
                    Text(" entries away from the corner, each an arbitrary value of "),
                    M(F.Id("q")),
                    Text(". Its corner is an arbitrary persistent letter. The "),
                    M(F.Id("L")),
                    Text(" bodies are arbitrary. All other cells follow.")),
                Paragraph(
                    Text("For example, let "),
                    M(F.Id("A"), Eq, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace),
                    Text(", let "),
                    M(F.Id("m"), Eq, D(8)),
                    Text(" and let the readout say whether a row is full. Every letter is a value of the "
                        + "readout and is persistent, so there are "),
                    M(D(2), Caret, Grp(D(8)), D(2), Caret, Grp(D(5, 6), F.Id("L"))),
                    Text(" stacks of "),
                    M(F.Id("L")),
                    Text(" layers.")),
                Paragraph(
                    Text("Hence a stack of "),
                    M(F.Id("L")),
                    Text(" layers carries between "),
                    M(F.Id("L")),
                    Text(" times "),
                    M(Log, Sp, F.Id("N")),
                    Text(" and this amount plus "),
                    M(F.Id("m"), Sp, Log, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert),
                    Text(", whatever the readout is. The limit in the last row is the topological entropy "
                        + "per layer of the space of towers.")),
                Paragraph(
                    Text("A given window corner is a possible hidden letter exactly if it lies in all sets "
                        + "of states allowed by the finite pasts. The bodies below the stack are free, so any "
                        + "readouts can be prescribed for their rows, and the allowed sets are the iterates "
                        + "of the coarse step."))))));

    private static DocumentBlock Theorem(
        string id, string name, string title, Formula formula, AssessedProvenance provenance,
        params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string id, string name, string title, Formula formula, AssessedProvenance provenance,
        params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula LayerStacksFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("L"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Op("Stacks"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("L"), Close, Eq, OpenBrace, Open, F.Id("w"), Underscore, Grp(F.Id("k")), Comma, Sp, F.Id("w"),
            Underscore, Grp(F.Id("k"), Plus, D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("w"), Underscore,
            Grp(F.Id("k"), Plus, F.Id("L"), Minus, D(1)), Close, Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Comma, SemiSpace, F.Id("k"), Sp,
            InMacro, Sp, Mathbb, Grp(F.Id("Z")), CloseBrace));

    private static Formula CoarseStepFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("S"), Sp, Colon, Sp, Op("Set"),
            Open, F.Id("A"), Close, Close, Comma),
        Row(
            Quad, Sp, Op("coarse"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("S"), Close, Eq, OpenBrace, F.Id("q"), Open, F.Id("u"), Close, Sp, Mid, Sp, F.Id("u"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, F.Id("A"), Comma, SemiSpace, F.Id("u"), Open, F.Id("i"), Underscore, Grp(D(0)),
            Close, Sp, InMacro, Sp, F.Id("S"), Comma, SemiSpace, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp,
            F.Id("I"), Close, Comma, SemiSpace, F.Id("j"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Rightarrow, Sp, F.Id("u"), Open, F.Id("j"), Close, Sp, InMacro, Sp, F.Id("q"), Open, F.Id("A"), Caret,
            Grp(F.Id("I")), Close, CloseBrace));

    private static Formula PersistentLettersFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Comma, SemiSpace, Op("P"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Eq, OpenBrace, F.Id("a"), Sp, InMacro, Sp,
            F.Id("A"), Sp, Mid, Sp, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, F.Id("a"), Sp, InMacro, Sp, Op("coarse"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Caret, Grp(F.Id("n")), Open, F.Id("A"), Close, CloseBrace));

    private static Formula NcardLayerStacksFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close,
            CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"),
            Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Open,
            F.Id("m"), Comma, Sp, F.Id("N"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace,
            F.Id("m"), Eq, Lvert, Sp, F.Id("I"), Sp, Rvert, Sp, Rightarrow, Sp, F.Id("N"), Eq, Lvert, Sp, Op("Body"),
            Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Rvert, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("L"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, D(1), Sp, Leq, Sp, F.Id("L"), Sp, Rightarrow, Sp, Lvert, Sp, Op("Stacks"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("L"), Close, Sp, Rvert, Eq, Lvert,
            Sp, Op("P"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Sp, Rvert, Sp,
            Lvert, Sp, F.Id("q"), Open, F.Id("A"), Caret, Grp(F.Id("I")), Close, Sp, Rvert, Caret, Grp(F.Id("m"),
            Minus, D(1)), F.Id("N"), Caret, Grp(F.Id("L")), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Op("Nonempty"), Open, F.Id("A"), Close, Sp, Rightarrow, Sp, Op("P"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Sp, Neq, Sp, Varnothing, Sp, Land, Sp,
            Forall, Sp, Open, F.Id("L"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, D(1), Sp,
            Leq, Sp, F.Id("L"), Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, F.Id("N"), Caret, Grp(F.Id("L")), Sp, Leq, Sp, Lvert, Sp, Op("Stacks"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("L"), Close, Sp, Rvert, Sp, Land,
            Sp, Lvert, Sp, Op("Stacks"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")),
            Open, F.Id("L"), Close, Sp, Rvert, Sp, Leq, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert, Caret, Grp(F.Id("m")),
            F.Id("N"), Caret, Grp(F.Id("L"))),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Lvert, Sp, Op("Stacks"), Underscore, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("L"), Close, Sp, Rvert, Eq, Lvert, Sp, F.Id("A"), Sp, Rvert,
            Caret, Grp(F.Id("m")), F.Id("N"), Caret, Grp(F.Id("L")), Sp, Leftrightarrow, Sp, Op("Surjective"), Open,
            F.Id("q"), Close, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Lim, Underscore, Grp(F.Id("L"), Sp, To, Sp, Infty), Sp, Frac, Grp(Log, Sp, Lvert, Sp,
            Op("Stacks"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("L"),
            Close, Sp, Rvert), Grp(F.Id("L")), Eq, F.Id("m"), Open, F.Id("m"), Minus, D(1), Close, Log, Sp, Lvert, Sp,
            F.Id("A"), Sp, Rvert));
}
