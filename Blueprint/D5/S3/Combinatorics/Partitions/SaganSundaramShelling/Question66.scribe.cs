using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramShelling;

internal sealed class SaganSundaramQuestion66Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The remainder-one ordered-partition poset has a pure shelling for every positive modulus.",
        H("Sagan–Sundaram’s shellability question"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sagan-sundaram-question-six-six"),
                DeclarationHandle.Create(Module + ".question66_pure_shellable"),
                H("Pure shellability of the remainder-one order complex"),
                StatementSource.FromAuthor(Disp(Settlement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For a positive integer d and every natural n, take the ordered partitions "
                        + "of the ground set of size n in which all nonempty blocks have size one "
                        + "modulo d. Order them by adjacent coarsening and adjoin a bottom.")),
                    Paragraph(Text(
                        "K is the chain complex after deleting the bottom and any genuine greatest "
                        + "element, with the empty face included. For n = 0 its facet cardinality R "
                        + "is zero. For n = k + 1, R is the integer quotient of k by d when n is "
                        + "one modulo d, and that quotient plus one otherwise.")),
                    Paragraph(Text(
                        "PureShellable means that the facets have a finite nonempty enumeration "
                        + "in which every facet has cardinality R. For every earlier facet F and "
                        + "later facet G, there is a facet H before G and a vertex in G outside F "
                        + "such that deleting that vertex from G gives the intersection of G and H.")),
                    Paragraph(Text(
                        "Start with the lexicographic singleton atoms and recursively put covers "
                        + "over earlier siblings first. This recovers a shelling by lexicographic "
                        + "comparison of ascending cover paths. When the one-block partition "
                        + "exists use it as top. Otherwise adjoin a top for the path comparison "
                        + "and delete it, retaining every native maximal partition as a vertex.")),
                    Paragraph(Text(
                        "The facet cardinality is zero exactly when n is at most one. The empty face is then the sole facet, including for n = 0. "
                        + "The shelling gives an affirmative answer to Question 6.6 under the "
                        + "paper’s proper-part convention for bounded posets."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sagan-sundaram-2026-question-6-6"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("full-native-order-complex"),
                DeclarationHandle.Create(Module + ".question66_full_pure_shellable"),
                H("Pure shellability of the full native order complex"),
                StatementSource.FromAuthor(Disp(Settlement(full: true))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every positive integer d and natural n, the chain complex of all "
                        + "vertices of the native poset, including the fresh bottom, has a pure shelling. "
                        + "When n = k + 1 the common facet cardinality is the integer quotient of k by d plus two. "
                        + "When n = 0 the complex is the single bottom vertex and its facet has cardinality one.")),
                    Paragraph(Text(
                        "The full complex L has facet cardinality T as above. It restores the genuine top when it exists and the fresh bottom "
                        + "by adding a comparable vertex to every facet. This preserves the facet exchange. "
                        + "The auxiliary top used in the unbounded case is never a native vertex. "
                        + "For positive ground size this settles the full source poset, as well as the "
                        + "proper-part version in the bounded-poset convention. At n = 0 the reduced "
                        + "complex has the sole empty facet by our convention."))),
                DescribeRole.Theorem))));

    internal static Formula Settlement(bool full = false)
    {
        var d = F.Id("d");
        var n = F.Id("n");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, d);
        var shellable = Call("PureShellable", Call(full ? "L" : "K", d, n), Call(full ? "T" : "R", d, n));
        var law = new Formula.Logic(positive, FormulaLogicOperator.Implies, shellable);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("d"), naturals,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), naturals, law));
    }
}
