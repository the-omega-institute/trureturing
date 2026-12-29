using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class UlamAnticodeFiveOrbitActionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relabelling and simultaneous reversal form the orbit action used to transport anchored certificate targets.",
        H("The orbit action on five-letter permutation families"),
        Blocks(
            Paragraph(Text(
                "A UlamAnticodeFiveCertificate.Family is a finite set of permutations of Fin 5. "
                + "In UlamAnticodeFiveCertificate.image labels rev F, the same label permutation "
                + "acts on the values of every member of F. When rev is true the action also "
                + "reverses the positions in every member. UlamAnticodeFiveCertificate.SameOrbit F G "
                + "means that some label permutation and reversal flag send F to G.")),
            Describe.Lean(DescribeId.Create("image-id"),
                DeclarationHandle.Create(Prefix + "image_id"), H("Identity action"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_id has "
                    + "type ∀ F : UlamAnticodeFiveCertificate.Family, "
                    + "UlamAnticodeFiveCertificate.image (Equiv.refl (Fin 5)) false F = F."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("image-comp"),
                DeclarationHandle.Create(Prefix + "image_comp"), H("Composition of actions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_comp has "
                    + "type, for first and second : UlamAnticodeFiveCertificate.Permutation, "
                    + "r and s : Bool, and F : UlamAnticodeFiveCertificate.Family, "
                    + "image second s (image first r F) = image (first.trans second) "
                    + "(Bool.xor r s) F. The value action composes in the written order and "
                    + "the two position reversals combine by exclusive-or."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("image-reverse-relabel"),
                DeclarationHandle.Create(Prefix + "image_reverse_relabel"),
                H("Reversal commutes with relabelling"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_reverse_relabel "
                    + "has type ∀ labels : UlamAnticodeFiveCertificate.Permutation, ∀ rev : Bool, "
                    + "∀ F : UlamAnticodeFiveCertificate.Family, image (Equiv.refl (Fin 5)) rev "
                    + "(image labels false F) = image labels false "
                    + "(image (Equiv.refl (Fin 5)) rev F)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("image-inverse"),
                DeclarationHandle.Create(Prefix + "image_inverse"), H("Inverse action"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_inverse "
                    + "has type ∀ labels : UlamAnticodeFiveCertificate.Permutation, ∀ rev : Bool, "
                    + "∀ F : UlamAnticodeFiveCertificate.Family, image labels.symm rev (image labels rev F) = F."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("image-inverse-right"),
                DeclarationHandle.Create(Prefix + "image_inverse_right"),
                H("Right inverse action"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_inverse_right "
                    + "applies to every label permutation, reversal flag and family. Applying the "
                    + "inverse labels and then the original labels, with the same flag in each "
                    + "action, also returns the original family."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("image-card"),
                DeclarationHandle.Create(Prefix + "image_card"), H("Cardinality is preserved"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.image_card "
                    + "has type ∀ labels : UlamAnticodeFiveCertificate.Permutation, ∀ rev : Bool, "
                    + "∀ F : UlamAnticodeFiveCertificate.Family, (image labels rev F).card = F.card."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("same-orbit-refl"),
                DeclarationHandle.Create(Prefix + "sameOrbit_refl"), H("Orbit reflexivity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.sameOrbit_refl "
                    + "has type ∀ F : UlamAnticodeFiveCertificate.Family, "
                    + "UlamAnticodeFiveCertificate.SameOrbit F F, witnessed by identity labels "
                    + "with the reversal flag set to false."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("same-orbit-symm"),
                DeclarationHandle.Create(Prefix + "sameOrbit_symm"), H("Orbit symmetry"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.sameOrbit_symm "
                    + "has type, for F,G : UlamAnticodeFiveCertificate.Family, "
                    + "UlamAnticodeFiveCertificate.SameOrbit F G → "
                    + "UlamAnticodeFiveCertificate.SameOrbit G F."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("same-orbit-trans"),
                DeclarationHandle.Create(Prefix + "sameOrbit_trans"), H("Orbit transitivity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.sameOrbit_trans "
                    + "has type, for F,G,H : UlamAnticodeFiveCertificate.Family, "
                    + "UlamAnticodeFiveCertificate.SameOrbit F G → "
                    + "UlamAnticodeFiveCertificate.SameOrbit G H → "
                    + "UlamAnticodeFiveCertificate.SameOrbit F H."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("word-family-relabel"),
                DeclarationHandle.Create(Prefix + "wordFamily_relabel"),
                H("The action read at word level"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.wordFamily_relabel "
                    + "holds for every label permutation and every family F. Taking the image "
                    + "with rev set to false and then mapping UlamAnticodeFiveClassification.wordEmbedding "
                    + "gives the same set of words as mapping wordEmbedding first and "
                    + "UlamAnticodeFive.relabel labels second. At each position the resulting "
                    + "letter is the label permutation applied to the original letter."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("target-orbit-bridge"),
                DeclarationHandle.Create(Prefix + "TargetOrbitBridge"),
                H("Target membership as an orbit-existence premise"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.TargetOrbitBridge "
                    + "is a proposition about every F of type UlamAnticodeFiveCertificate.Family and "
                    + "every labels of type UlamAnticodeFiveCertificate.Permutation. If "
                    + "UlamAnticodeFiveClassification.anchoredRankFamily "
                    + "((F.map UlamAnticodeFiveClassification.wordEmbedding).map "
                    + "(UlamAnticodeFive.relabel labels)) belongs to "
                    + "UlamAnticodeFiveCertificate.targets, there is an index i in Fin 3 with "
                    + "UlamAnticodeFiveCertificate.SameOrbit F (UlamAnticodeFiveCertificate.representative i)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exists-orbit-of-maximum"),
                DeclarationHandle.Create(Prefix + "exists_orbit_of_maximum"),
                H("A maximum family has an orbit representative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.exists_orbit_of_maximum "
                    + "assumes UlamAnticodeFiveCertificate.WordBinding and TargetOrbitBridge. "
                    + "For any admissible family F of cardinality eighteen, it gives an index "
                    + "i in Fin 3 with SameOrbit F (representative i). The theorem "
                    + "UlamAnticodeFiveClassification.anchored_target_of_admissible finds a relabelling "
                    + "that reaches a target, and TargetOrbitBridge gives the orbit relation for F."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("representative-separation"),
                DeclarationHandle.Create(Prefix + "RepresentativeSeparation"),
                H("The separation predicate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.RepresentativeSeparation "
                    + "is a proposition about indices i and j in Fin 3 with i < j. For every "
                    + "label permutation and either reversal flag, the image of representative i "
                    + "differs from representative j."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("unique-representative-of-maximum"),
                DeclarationHandle.Create(Prefix + "unique_representative_of_maximum"),
                H("Uniqueness after transport and separation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.unique_representative_of_maximum "
                    + "assumes UlamAnticodeFiveCertificate.WordBinding, TargetOrbitBridge and "
                    + "RepresentativeSeparation. For any admissible family F of cardinality eighteen, "
                    + "it gives a unique index i in Fin 3 with SameOrbit F (representative i). "
                    + "If a second index also represented F, the two orbit relations would give "
                    + "an action from the representative with the smaller index to the one with "
                    + "the larger index, contradicting separation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-of-orbit-bridge"),
                DeclarationHandle.Create(Prefix + "result_of_orbit_bridge"),
                H("Assembling the classification result"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction.result_of_orbit_bridge "
                    + "takes UlamAnticodeFiveCertificate.WordBinding, TargetOrbitBridge, "
                    + "the hypothesis that representative i is admissible and has eighteen members "
                    + "for every i in Fin 3, and RepresentativeSeparation. It proves "
                    + "UlamAnticodeFiveCertificate.Result. The cardinality bound for every admissible "
                    + "family comes from UlamAnticodeFiveClassification.upper_bound. The other two "
                    + "clauses give attainment by each representative and the unique representative "
                    + "index for each admissible family of size eighteen."))),
                DescribeRole.Theorem))));
}
