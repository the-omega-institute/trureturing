using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowStabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Small overlap at two shifts bounds the loss of their difference, and bounded loss on a symmetric generating set controls its entire generated subgroup.",
        H("Translation loss and subgroup stability"),
        Blocks(
            Paragraph(Text("Here S,T,A are finite subsets of ZMod n, a,b,t,x are group elements and K is natural. Results requiring finite ambient order take n positive. Let L denote shiftLoss, Q denote translate and R denote representations. The notation cl(A) means the additive subgroup closure of A.")),
            Node("translate", "Translate", DescribeRole.Definition,
                Seq(
                F.Id("Q"), Open, F.Id("S"), Comma, F.Id("t"), Close, Eq, Operatorname, Grp(F.Id("image")),
                Open, F.Id("x"), Mapsto, Sp, F.Id("x"), Plus, F.Id("t"), Comma, F.Id("S"), Close),
                "Translation is the image under addition of the specified displacement."),
            Node("mem_translate", "Membership in a translate", DescribeRole.Theorem,
                Seq(
                F.Id("x"), InMacro, Sp, F.Id("Q"), Open, F.Id("S"), Comma, F.Id("t"), Close, Iff, Sp,
                F.Id("x"), Minus, F.Id("t"), InMacro, Sp, F.Id("S")),
                "The backward translate is the inverse map."),
            Node("card_translate", "Translation preserves size", DescribeRole.Theorem,
                Seq(
                Bar, F.Id("Q"), Open, F.Id("S"), Comma, F.Id("t"), Close, Bar, Eq, Bar, F.Id("S"), Bar),
                "Addition by a fixed element is injective."),
            Node("translate_translate", "Composition of translations", DescribeRole.Theorem,
                Seq(
                F.Id("Q"), Open, F.Id("Q"), Open, F.Id("S"), Comma, F.Id("a"), Close, Comma, F.Id("b"),
                Close, Eq, F.Id("Q"), Open, F.Id("S"), Comma, F.Id("a"), Plus, F.Id("b"), Close),
                "Associativity of addition composes the translations."),
            Node("translate_sdiff", "Translation of a difference", DescribeRole.Theorem,
                Seq(
                F.Id("Q"), Open, F.Id("S"), Setminus, Sp, F.Id("T"), Comma, F.Id("a"), Close, Eq,
                F.Id("Q"), Open, F.Id("S"), Comma, F.Id("a"), Close, Setminus, Sp, F.Id("Q"), Open,
                F.Id("T"), Comma, F.Id("a"), Close),
                "The same bijection acts on both finite sets."),
            Node("shiftLoss", "Translation loss", DescribeRole.Definition,
                Seq(
                F.Id("L"), Open, F.Id("S"), Comma, F.Id("t"), Close, Eq, Bar, F.Id("Q"), Open, F.Id("S"),
                Comma, F.Id("t"), Close, Setminus, Sp, F.Id("S"), Bar),
                "Since the two finite sets have equal size, this loss is half their symmetric-difference cardinality."),
            Node("shiftLoss_add_le", "Subadditive loss", DescribeRole.Theorem,
                Seq(
                F.Id("L"), Open, F.Id("S"), Comma, F.Id("a"), Plus, F.Id("b"), Close, Le, Sp, F.Id("L"),
                Open, F.Id("S"), Comma, F.Id("a"), Close, Plus, F.Id("L"), Open, F.Id("S"), Comma,
                F.Id("b"), Close),
                "An element lost under a composite translation is accounted for in at least one of the component losses."),
            Node("representations_eq_inter", "Representations as overlap", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("x"), InMacro, Sp, F.Id("S"), Comma, Minus, F.Id("x"), InMacro, Sp,
                F.Id("S"), Close, Implies, Sp, F.Id("R"), Open, F.Id("S"), Comma, F.Id("t"), Close, Eq,
                F.Id("S"), Operatorname, Grp(F.Id("inter")), Sp, F.Id("Q"), Open, F.Id("S"), Comma,
                F.Id("t"), Close),
                "Negation closure identifies the reflected set with S."),
            Node("shiftLoss_sub_le", "Small overlaps control differences", DescribeRole.Theorem,
                Seq(
                Open, Forall, Sp, F.Id("x"), InMacro, Sp, F.Id("S"), Comma, Minus, F.Id("x"), InMacro, Sp,
                F.Id("S"), Close, Land, Sp, F.Id("n"), Le, Sp, D(2), Bar, F.Id("S"), Bar, Implies, Sp,
                F.Id("L"), Open, F.Id("S"), Comma, F.Id("a"), Minus, F.Id("b"), Close, Le, Sp, Bar,
                F.Id("R"), Open, F.Id("S"), Comma, F.Id("a"), Close, Bar, Plus, Bar, F.Id("R"), Open,
                F.Id("S"), Comma, F.Id("b"), Close, Bar),
                "Density at least one half makes both translated sets close to the complement of S whenever their overlaps are small."),
            Node("subgroup_shiftLoss_bound", "Uniform loss on the generated subgroup", DescribeRole.Theorem,
                Seq(
                D(0), InMacro, Sp, F.Id("A"), Land, Open, Forall, Sp, F.Id("a"), InMacro, Sp, F.Id("A"),
                Comma, Minus, F.Id("a"), InMacro, Sp, F.Id("A"), Close, Land, Open, Forall, Sp, F.Id("a"),
                InMacro, Sp, F.Id("A"), Comma, F.Id("L"), Open, F.Id("S"), Comma, F.Id("a"), Close, Le, Sp,
                F.Id("K"), Close, Land, Sp, F.Id("b"), InMacro, Operatorname, Grp(F.Id("cl")), Open,
                F.Id("A"), Close, Implies, Exists, Sp, F.Id("q"), InMacro, Mathbb, Grp(F.Id("N")), Comma,
                F.Id("q"), Bar, F.Id("A"), Bar, Lt, D(3), Bar, Operatorname, Grp(F.Id("cl")), Open,
                F.Id("A"), Close, Bar, Land, Sp, F.Id("L"), Open, F.Id("S"), Comma, F.Id("b"), Close, Le,
                Sp, F.Id("Kq")),
                "A shortest walk in the Cayley step graph has disjoint translated neighborhoods along every third vertex. This bounds its length by the subgroup size relative to the step set. Subadditivity then bounds the loss of the endpoint."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
