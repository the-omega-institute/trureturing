using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class PrimeSupportPeriodReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/PrimeSupportPeriodReduction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime support reduction.",
        H("Prime support reduction"),
        Blocks(
            Describe.Lean(DescribeId.Create("mul-residue-hom-int-cast"), DeclarationHandle.Create(Module + ".mulResidueHom_intCast"),
                H("Mulresiduehom intcast"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The multiplication map on an integer residue agrees with multiplication by p after casting into the target cyclic group."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mul-residue-hom-injective"), DeclarationHandle.Create(Module + ".mulResidueHom_injective"),
                H("Mulresiduehom injective"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero p, multiplication by p injects residues modulo d into residues modulo p times d."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("remove-prime-indexed"), DeclarationHandle.Create(Module + ".remove_prime_indexed"),
                H("Remove prime indexed"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("A prime dividing the period but coprime to the first index-set size can be removed from the period by dilating and restricting the complement to the zero class modulo that prime."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("injective-left-of-bijective-add"), DeclarationHandle.Create(Module + ".injective_left_of_bijective_add"),
                H("Injective left of bijective add"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An addition bijection forces the first indexed family to be injective. Surjectivity at zero supplies a member of the second family."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("indexed-iff-factors-image"), DeclarationHandle.Create(Module + ".indexed_iff_factors_image"),
                H("Indexed iff factors image"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Bijective indexed addition is equivalent to injective reduction of the first set and a factorization of the reduced set with the other factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-prime-support-period"), DeclarationHandle.Create(Module + ".exists_prime_support_period"),
                H("Exists prime support period"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("Iterating prime removal produces a positive divisor of the original period with exactly the prime divisors of the first index-set size."))), DescribeRole.Theorem))));
}
