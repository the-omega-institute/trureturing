using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class IntegerTilingPeriodicityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/IntegerTilingPeriodicity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Periodicity of finite integer tilings.",
        H("Periodicity of finite integer tilings"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodic-complement"), DeclarationHandle.Create(Module + ".periodic_complement"),
                H("Periodic complement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("Every complement in a tiling by a finite integer tile is periodic. Its pattern on an interval of the tile's diameter determines each adjacent value by uniqueness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("factorization-of-periodic-complement"), DeclarationHandle.Create(Module + ".factorization_of_periodic_complement"),
                H("Factorization of periodic complement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("A positive period of the complement of an integer tiling gives a bijective cyclic addition map after reduction modulo that period."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tiles-of-cyclic-factorization"), DeclarationHandle.Create(Module + ".tiles_of_cyclic_factorization"),
                H("Tiles of cyclic factorization"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("A bijective addition map into ZMod N gives an integer tiling by pulling its complement back to the integers. The implication also covers N = 0, where ZMod 0 is the integers."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tiles-iff-cyclic-factorization"), DeclarationHandle.Create(Module + ".tiles_iff_cyclic_factorization"),
                H("Tiles iff cyclic factorization"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("An integer set tiles exactly when it has a bijective cyclic addition map at some positive period."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-prime-support-factorization"), DeclarationHandle.Create(Module + ".exists_prime_support_factorization"),
                H("Exists prime support factorization"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("A finite integer tile has injective reduction at a positive cyclic factorization period supported exactly on the primes of its cardinality."))), DescribeRole.Theorem))));
}
