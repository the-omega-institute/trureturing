using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic;

internal sealed class SubshiftConjugacyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/SubshiftConjugacy.";
    private static readonly LibraryNoteRef SymbolicDynamics =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lindmarcus2021symbolic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A letter-by-letter bijection between two subshifts over compact alphabets is a conjugacy, and "
        + "conjugate subshifts have the same number of points of every period.",
        H("Conjugacy of two-sided subshifts"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("X")),
                Text(" be a topological space, called the alphabet. The shift "),
                M(SigmaLower),
                Text(" acts on bi-infinite sequences by "),
                M(
                    Open, SigmaLower, Sp, F.Id("x"), Close, Underscore, Grp(F.Id("k")), Eq, F.Id("x"), Underscore,
                    Grp(F.Id("k"), Plus, D(1))),
                Text(". A two-sided subshift over "),
                M(F.Id("X")),
                Text(" is a closed set of sequences "),
                M(F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("X")),
                Text(", in the product topology, that every power of "),
                M(SigmaLower),
                Text(" maps into itself. The full shift consists of all sequences.")),
            Paragraph(
                Text("Two subshifts are regarded as the same dynamical system if a homeomorphism between "
                    + "them respects the shift. The set of homeomorphisms from "),
                M(F.Id("S")),
                Text(" onto "),
                M(F.Id("T")),
                Text(" is written "),
                M(Op("Homeo"), Open, F.Id("S"), Comma, Sp, F.Id("T"), Close),
                Text(".")),
            Definition("subshift-conjugacy-conjugate", "Conjugate", "Conjugate subshifts",
                ConjugateFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("The homeomorphism "),
                    M(F.Id("e")),
                    Text(" also commutes with every power of the shift."))),
            Theorem("subshift-conjugacy-exists-homeomorph-of-letter", "exists_homeomorph_of_letter", "Bijections that act letter by letter",
                ExistsHomeomorphOfLetterFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("BijOn"), Open, F.Id("h"), Comma, Sp, F.Id("S"), Comma, Sp, F.Id("T"), Close),
                    Text(" says that "),
                    M(F.Id("h")),
                    Text(" maps "),
                    M(F.Id("S")),
                    Text(" bijectively onto "),
                    M(F.Id("T")),
                    Text(". If applying one continuous map "),
                    M(F.Id("f")),
                    Text(" to every letter does this, then it is a conjugacy, and nothing has to be checked "
                        + "about the inverse.")),
                Paragraph(
                    Text("The set "),
                    M(F.Id("S")),
                    Text(" is compact as a closed subset of a product of compact spaces. A continuous "
                        + "bijection from a compact space to a Hausdorff space is a homeomorphism. Acting "
                        + "letter by letter commutes with the shift."))),
            Theorem("subshift-conjugacy-encard-periodic-of-conjugate", "encard_periodic_of_conjugate", "Periodic points are counted equally",
                EncardPeriodicOfConjugateFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("Sizes are natural numbers or infinity, so the statement also covers infinite sets "
                        + "of periodic points. A conjugacy commutes with "),
                    M(SigmaLower, Caret, Grp(F.Id("n"))),
                    Text(", so it matches the sequences fixed by "),
                    M(SigmaLower, Caret, Grp(F.Id("n"))),
                    Text(" on both sides. Different periodic counts therefore show that two subshifts are "
                        + "not conjugate."))))));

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

    private static Formula ConjugateFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("X"), Comma, Sp, F.Id("Y"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Topology"), Open, F.Id("X"), Close, CloseBracket, OpenBracket, Op("Topology"), Open, F.Id("Y"), Close,
            CloseBracket, Open, F.Id("S"), Sp, Colon, Sp, Op("Subshift"), Open, F.Id("X"), Close, Close, Open,
            F.Id("T"), Sp, Colon, Sp, Op("Subshift"), Open, F.Id("Y"), Close, Close, Comma),
        Row(
            Quad, Sp, Op("Conj"), Open, F.Id("S"), Comma, Sp, F.Id("T"), Close, Sp, Leftrightarrow, Sp, Exists, Sp,
            F.Id("e"), Sp, InMacro, Sp, Op("Homeo"), Open, F.Id("S"), Comma, Sp, F.Id("T"), Close, Comma, SemiSpace,
            Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("S"), Comma, SemiSpace, F.Id("e"), Open, SigmaLower, Sp,
            F.Id("x"), Close, Eq, SigmaLower, Open, F.Id("e"), Open, F.Id("x"), Close, Close));

    private static Formula ExistsHomeomorphOfLetterFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("X"), Comma, Sp, F.Id("Y"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Topology"), Open, F.Id("X"), Close, CloseBracket, OpenBracket, Op("Topology"), Open, F.Id("Y"), Close,
            CloseBracket, OpenBracket, Op("Compact"), Open, F.Id("X"), Close, CloseBracket, OpenBracket,
            Op("Hausdorff"), Open, F.Id("Y"), Close, CloseBracket, Open, F.Id("S"), Sp, Colon, Sp, Op("Subshift"),
            Open, F.Id("X"), Close, Close, Open, F.Id("T"), Sp, Colon, Sp, Op("Subshift"), Open, F.Id("Y"), Close,
            Close, Open, F.Id("f"), Sp, Colon, Sp, F.Id("X"), Sp, To, Sp, F.Id("Y"), Close, Comma),
        Row(
            Quad, Sp, Op("Continuous"), Open, F.Id("f"), Close, Sp, Rightarrow, Sp, Op("BijOn"), Open, F.Id("x"), Sp,
            Mapsto, Sp, Open, F.Id("f"), Open, F.Id("x"), Underscore, Grp(F.Id("k")), Close, Close, Underscore,
            Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))), Comma, Sp, F.Id("S"), Comma, Sp, F.Id("T"),
            Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Exists, Sp, F.Id("e"), Sp, InMacro, Sp, Op("Homeo"), Open, F.Id("S"), Comma, Sp, F.Id("T"),
            Close, Comma, SemiSpace, Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("S"), Comma, SemiSpace,
            Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("e"),
            Open, F.Id("x"), Close, Underscore, Grp(F.Id("k")), Eq, F.Id("f"), Open, F.Id("x"), Underscore,
            Grp(F.Id("k")), Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("S"), Comma, SemiSpace,
            F.Id("e"), Open, SigmaLower, Sp, F.Id("x"), Close, Eq, SigmaLower, Open, F.Id("e"), Open, F.Id("x"),
            Close, Close));

    private static Formula EncardPeriodicOfConjugateFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("X"), Comma, Sp, F.Id("Y"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Topology"), Open, F.Id("X"), Close, CloseBracket, OpenBracket, Op("Topology"), Open, F.Id("Y"), Close,
            CloseBracket, Open, F.Id("S"), Sp, Colon, Sp, Op("Subshift"), Open, F.Id("X"), Close, Close, Open,
            F.Id("T"), Sp, Colon, Sp, Op("Subshift"), Open, F.Id("Y"), Close, Close, Comma, SemiSpace, Op("Conj"),
            Open, F.Id("S"), Comma, Sp, F.Id("T"), Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("n"), Sp, Colon,
            Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Lvert, Sp, OpenBrace, F.Id("x"), Sp, InMacro, Sp, F.Id("S"), Sp, Mid, Sp, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("x"), Underscore,
            Grp(F.Id("k"), Plus, F.Id("n")), Eq, F.Id("x"), Underscore, Grp(F.Id("k")), CloseBrace, Sp, Rvert, Eq,
            Lvert, Sp, OpenBrace, F.Id("y"), Sp, InMacro, Sp, F.Id("T"), Sp, Mid, Sp, Forall, Sp, Open, F.Id("k"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("y"), Underscore, Grp(F.Id("k"), Plus,
            F.Id("n")), Eq, F.Id("y"), Underscore, Grp(F.Id("k")), CloseBrace, Sp, Rvert));
}
