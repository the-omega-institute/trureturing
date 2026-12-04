using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class CyclicDivisorExclusionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic divisor exclusion.",
        H("Cyclic divisor exclusion"),
        Blocks(
            Describe.Lean(DescribeId.Create("bijective-prime-nsmul-add"), DeclarationHandle.Create(Module + ".bijective_prime_nsmul_add"),
                H("Bijective prime nsmul add"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/covenmeyerowitz1999tilings")),
                Blocks(Paragraph(Text("If addition bijects two finite index sets with a finite abelian group, multiplying the first family's values by a prime coprime to its size preserves bijectivity. Frobenius and the all-elements sum in the group algebra prove the finite form of the dilation lemma."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("difference-gcd-eq-iff-add-order-of-eq"), DeclarationHandle.Create(Module + ".differenceGcd_eq_iff_addOrderOf_eq"),
                H("Differencegcd eq iff addorderof eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two residues modulo a positive modulus have the same gcd with the modulus exactly when their additive orders agree."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-unit-mul-eq-of-add-order-of-eq"), DeclarationHandle.Create(Module + ".exists_unit_mul_eq_of_addOrderOf_eq"),
                H("Exists unit mul eq of addorderof eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Residues of equal additive order in a finite cyclic group are related by multiplication by a unit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unit-dilate"), DeclarationHandle.Create(Module + ".unit_dilate"),
                H("Unit dilate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplication of the first factor by any unit preserves a cyclic factorization. Prime dilation is iterated on the canonical representative, which is coprime to the modulus. At modulus 1 this representative is zero and multiplication fixes the only residue."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("factors-iff-card-and-excludes"), DeclarationHandle.Create(Module + ".factors_iff_card_and_excludes"),
                H("Factors iff card and excludes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/sands1979keller")),
                Blocks(Paragraph(Text("Two sets factor the cyclic group precisely when their cardinalities multiply to the modulus and their distinct-pair difference gcd sets are disjoint. A collision yields a shared gcd. Conversely a shared gcd gives a collision after unit dilation."))), DescribeRole.Theorem))));
}
