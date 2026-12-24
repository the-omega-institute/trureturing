using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowProbabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite assignment weights have total mass one and factor on disjoint coordinate pairs, enabling a union bound for bad coloring events.",
        H("Finite independent color weights"),
        Blocks(
            Paragraph(Text("I and J are arbitrary finite types. The coordinate weights w map I \u00d7 Fin 2 to the reals in curried form. Assignments k map I to Fin 2, events E and F are predicates on assignments, and an indexed family of events is denoted by E(j). Write W for assignmentWeight and M for eventMass.")),
            Node("assignmentWeight", "Assignment weight", DescribeRole.Definition,
                Seq(
                F.Id("W"), Open, F.Id("w"), Comma, F.Id("k"), Close, Eq, Prod, Underscore,
                Grp(F.Id("i"), InMacro, Sp, F.Id("I")), F.Id("w"), Open, F.Id("i"), Comma, F.Id("k"), Open,
                F.Id("i"), Close, Close),
                "The product extends over every coordinate, including the empty product."),
            Node("eventMass", "Event mass", DescribeRole.Definition,
                Seq(
                F.Id("M"), Open, F.Id("w"), Comma, F.Id("E"), Close, Eq, Sum, Underscore,
                Grp(F.Id("k"), Colon, F.Id("E"), Open, F.Id("k"), Close), Sp, F.Id("W"), Open, F.Id("w"),
                Comma, F.Id("k"), Close),
                "The sum ranges over all finite assignments satisfying E."),
            Node("total_mass", "Normalization", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("i"), Comma, Sum, Underscore,
                Grp(F.Id("c"), InMacro, Operatorname, Grp(F.Id("Fin")), Open, D(2), Close), F.Id("w"),
                Open, F.Id("i"), Comma, F.Id("c"), Close, Eq, D(1), Close, Implies, Sp, F.Id("M"), Open,
                F.Id("w"), Comma, Operatorname, Grp(F.Id("True")), Close, Eq, D(1)),
                "Summing the product over all assignments factors into the product of the coordinate sums."),
            Node("mass_mono", "Monotonicity", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("i"), Comma, F.Id("c"), Comma, D(0), Le, Sp, F.Id("w"), Open,
                F.Id("i"), Comma, F.Id("c"), Close, Close, Land, Open, Forall, Sp, F.Id("k"), Comma,
                F.Id("E"), Open, F.Id("k"), Close, Implies, Sp, F.Id("F"), Open, F.Id("k"), Close, Close,
                Implies, Sp, F.Id("M"), Open, F.Id("w"), Comma, F.Id("E"), Close, Le, Sp, F.Id("M"), Open,
                F.Id("w"), Comma, F.Id("F"), Close),
                "Inclusion of events and nonnegative summands give monotonicity."),
            Node("exists_avoiding_events", "Avoiding all bad events", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("i"), Comma, F.Id("c"), Comma, D(0), Le, Sp, F.Id("w"), Open,
                F.Id("i"), Comma, F.Id("c"), Close, Close, Land, Open, Forall, Sp, F.Id("i"), Comma, Sum,
                Underscore, F.Id("c"), Sp, F.Id("w"), Open, F.Id("i"), Comma, F.Id("c"), Close, Eq, D(1),
                Close, Land, Sum, Underscore, Grp(F.Id("j"), InMacro, Sp, F.Id("J")), F.Id("M"), Open,
                F.Id("w"), Comma, F.Id("E"), Open, F.Id("j"), Close, Close, Lt, D(1), Implies, Exists, Sp,
                F.Id("k"), Colon, F.Id("I"), To, Operatorname, Grp(F.Id("Fin")), Open, D(2), Close, Comma,
                Forall, Sp, F.Id("j"), Comma, Neg, Sp, F.Id("E"), Open, F.Id("j"), Close, Open, F.Id("k"),
                Close),
                "If every assignment lay in a bad event, its weight would be counted at least once by the sum of event masses, contrary to normalization."),
            Node("disjoint_pair_mass", "Exact disjoint-pair factorization", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("i"), Comma, Sum, Underscore, F.Id("c"), Sp, F.Id("w"), Open,
                F.Id("i"), Comma, F.Id("c"), Close, Eq, D(1), Close, Land, Operatorname,
                Grp(F.Id("Injective")), Open, F.Id("f"), Close, Implies, Sp, F.Id("M"), Open, F.Id("w"),
                Comma, F.Id("k"), Mapsto, Forall, Sp, F.Id("j"), Comma, F.Id("k"), Open, F.Id("f"), Open,
                F.Id("j"), Comma, D(0), Close, Close, Eq, F.Id("k"), Open, F.Id("f"), Open, F.Id("j"),
                Comma, D(1), Close, Close, Close, Eq, Prod, Underscore,
                Grp(F.Id("j"), InMacro, Sp, F.Id("J")), Sum, Underscore,
                Grp(F.Id("c"), InMacro, Operatorname, Grp(F.Id("Fin")), Open, D(2), Close), F.Id("w"),
                Open, F.Id("f"), Open, F.Id("j"), Comma, D(0), Close, Comma, F.Id("c"), Close, F.Id("w"),
                Open, F.Id("f"), Open, F.Id("j"), Comma, D(1), Close, Comma, F.Id("c"), Close),
                "Here f maps J × Fin 2 to I. Injectivity makes the selected pairs disjoint. Summing over unconstrained coordinates gives factors one, while the two coordinates of each constrained pair must take the same color."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
