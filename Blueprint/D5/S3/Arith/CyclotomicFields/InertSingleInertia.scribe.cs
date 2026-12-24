using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class InertSingleInertiaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Single inertia eliminates the marked class obstruction in the inert golden branch",
        H("Single inertia eliminates the marked class obstruction in the inert golden branch"), Blocks(
            Describe.Lean(DescribeId.Create("inertia-eq-top-of-no-prime-index"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertSingleInertia.inertia_eq_top_of_no_prime_index"),
                H("A finite p-group is exhausted by an inertia subgroup missed by no index-p quotient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a genuine cyclic p-power golden extension with a unique totally ramified inert prime, a proper subgroup of the Hilbert p-class Galois group containing inertia would give an everywhere-unramified cyclic degree-p extension of the base. The group theorem checks this prime-index reduction. Coprime descent and exact discriminant, inertness, Eisenstein and norm computations for the real cubic at 47 are separate Lean endpoints. The class-field assembly and the actual marked-prime principality argument are written; no Wall-Sun-Sun prime is exhibited or excluded."))), DescribeRole.Theorem))));
}
